/-
Copyright 2026 Lucas Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import NonNestedMatching.Lifting

/-!
# Polarized linear-horizon obstruction family $G_{\mathrm{polar}}(n)$

Formalizes the polarized colouring `polarColoring n` on `Fin (3 * n - 1)` ($n \ge 3$), partitioning
the ordered vertex set into $A = [0, n - 2]$, $B = [n - 1, 2n - 1]$, and $C = [2n, 3n - 2]$.

Main exported theorems:
- `isSafeEdge_polar_blocks`: for every $n \ge 3$, every subset `S : Finset (Fin (3 * n - 1))`
  with `S.card ≤ n - 2`, and every upper-triangular pair `e = (u, v)` (`u < v`) satisfying
  `IsSafeEdge S e`, either `v.1 < n - 1` (both endpoints in $A$) or `2 * n ≤ u.1` (both in $C$).
- `polarized_safe_horizon_obstruction`: under the same hypotheses, every `IsSafeEdge S`
  `false`-matching `M_R` and `IsSafeEdge S` `true`-matching `M_B` in `S` satisfy
  `2 * (M_R.card + M_B.card) ≤ S.card` (from which the companion manuscript derives that no
  non-empty `S` with `S.card ≤ n - 2` satisfies
  `S.card ≤ min (2 * M_R.card + M_B.card) (M_R.card + 2 * M_B.card)`).
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-- Polarized 2-colouring on `Fin (3 * n - 1)` ($A = [0, n - 2]$, $B = [n - 1, 2n - 1]$,
$C = [2n, 3n - 2]$): `false` on $A \times (A \cup B)$, `true` on $(B \cup C) \times C$, and
endpoint-sum parity on $A \times C$ and $B \times B$. -/
def polarColoring (n : ℕ) (e : Fin (3 * n - 1) × Fin (3 * n - 1)) : Bool :=
  if e.1.1 < n - 1 ∧ e.2.1 < 2 * n then false
  else if n - 1 ≤ e.1.1 ∧ 2 * n ≤ e.2.1 then true
  else decide ((e.1.1 + e.2.1) % 2 = 1)

/-- Discrete interval `{x : Fin m | lo ≤ x.1 ∧ x.1 < hi}`. -/
def finInterval (m lo hi : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x : Fin m => lo ≤ x.1 ∧ x.1 < hi)

theorem mem_finInterval {m lo hi : ℕ} {x : Fin m} :
    x ∈ finInterval m lo hi ↔ lo ≤ x.1 ∧ x.1 < hi := by
  simp [finInterval]

theorem card_finInterval {m lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ m) :
    (finInterval m lo hi).card = hi - lo := by
  let d : ℕ := hi - lo
  let f : {k // k ∈ Finset.range d} → Fin m := fun ⟨k, hk⟩ =>
    ⟨lo + k, by have hr := Finset.mem_range.mp hk; omega⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a, _⟩ ⟨b, _⟩ hab
    dsimp [f] at hab
    have heq : lo + a = lo + b := Fin.mk.inj hab
    apply Subtype.ext
    dsimp
    omega
  have heq : finInterval m lo hi = (Finset.range d).attach.image f := by
    ext x
    simp only [mem_finInterval, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hkd : x.1 - lo ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      refine ⟨⟨x.1 - lo, hkd⟩, Fin.ext ?_⟩
      dsimp [f]
      omega
    · rintro ⟨⟨k, hk⟩, rfl⟩
      have hr := Finset.mem_range.mp hk
      dsimp [f]
      exact ⟨by omega, by omega⟩
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_attach, Finset.card_range]

private theorem exists_not_mem_of_lt_card {α : Type*} [DecidableEq α] {T S : Finset α}
    (h : S.card < T.card) : ∃ x ∈ T, x ∉ S := by
  by_contra hno
  have hsub : T ⊆ S := fun x hxT => by
    by_contra hxS
    exact hno ⟨x, hxT, hxS⟩
  exact Nat.lt_irrefl _ (lt_of_lt_of_le h (Finset.card_le_card hsub))

private theorem exists_two_lt_not_mem {m : ℕ} {T S : Finset (Fin m)}
    (h : S.card + 2 ≤ T.card) :
    ∃ x y : Fin m, x ∈ T ∧ x ∉ S ∧ y ∈ T ∧ y ∉ S ∧ x < y := by
  have hsub : T ⊆ (T \ S) ∪ S := fun x hx => by
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_right _ hxS
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
  have hle1 : T.card ≤ ((T \ S) ∪ S).card := Finset.card_le_card hsub
  have hle2 : ((T \ S) ∪ S).card ≤ (T \ S).card + S.card := Finset.card_union_le _ _
  have hgt1 : 1 < (T \ S).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
  obtain ⟨haT, haS⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbT, hbS⟩ := Finset.mem_sdiff.mp hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ⟨a, b, haT, haS, hbT, hbS, hlt⟩
  · exact absurd rfl hab
  · exact ⟨b, a, hbT, hbS, haT, haS, hgt⟩

private theorem two_mul_card_le_of_endpoints_mem {m : ℕ} {M : Finset (Fin m × Fin m)}
    {X : Finset (Fin m)} (hM : IsMatching M) (hend : ∀ e ∈ M, e.1 ∈ X ∧ e.2 ∈ X) :
    2 * M.card ≤ X.card := by
  have hinj1 : Set.InjOn Prod.fst (M : Set (Fin m × Fin m)) := by
    intro e he f hf hef
    rw [Finset.mem_coe] at he hf
    by_contra hne
    exact (hM.2 e he f hf hne).1 hef
  have hinj2 : Set.InjOn Prod.snd (M : Set (Fin m × Fin m)) := by
    intro e he f hf hef
    rw [Finset.mem_coe] at he hf
    by_contra hne
    exact (hM.2 e he f hf hne).2.2.2 hef
  let L₁ : Finset (Fin m) := M.image Prod.fst
  let L₂ : Finset (Fin m) := M.image Prod.snd
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp hx2
    by_cases hsame : e = f
    · subst hsame
      exact lt_irrefl e.1 (hfeq.symm ▸ hM.1 e he)
    · exact (hM.2 e he f hf hsame).2.1 hfeq.symm
  have hsub : L₁ ∪ L₂ ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
      exact (hend e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx2
      exact (hend e he).2
  have hle : (L₁ ∪ L₂).card ≤ X.card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  change (M.image Prod.fst).card + (M.image Prod.snd).card ≤ X.card at hle
  rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2] at hle
  omega

/-- Below horizon `S.card ≤ n - 2`, every safe edge `(u, v)` (`u < v`) of `S` lies strictly inside
$A = [0, n - 2]$ or strictly inside $C = [2n, 3n - 2]$. -/
theorem isSafeEdge_polar_blocks {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin (3 * n - 1))}
    (hS : S.card ≤ n - 2) {e : Fin (3 * n - 1) × Fin (3 * n - 1)}
    (hlt : e.1 < e.2) (hSafe : IsSafeEdge S e) :
    e.2.1 < n - 1 ∨ 2 * n ≤ e.1.1 := by
  by_contra hmid
  have h1 : n - 1 ≤ e.2.1 := by omega
  have h2 : e.1.1 < 2 * n := by omega
  have hA_card : (finInterval (3 * n - 1) 0 (n - 1)).card = n - 1 := by
    rw [card_finInterval (by omega) (by omega)]
    omega
  have hC_card : (finInterval (3 * n - 1) (2 * n) (3 * n - 1)).card = n - 1 := by
    rw [card_finInterval (by omega) (by omega)]
    omega
  obtain ⟨aStar, haMem, haOut⟩ := exists_not_mem_of_lt_card
    (T := finInterval (3 * n - 1) 0 (n - 1)) (S := S) (by rw [hA_card]; omega)
  obtain ⟨cStar, hcMem, hcOut⟩ := exists_not_mem_of_lt_card
    (T := finInterval (3 * n - 1) (2 * n) (3 * n - 1)) (S := S) (by rw [hC_card]; omega)
  have ha_lt : aStar.1 < n - 1 := (mem_finInterval.mp haMem).2
  have hc_ge : 2 * n ≤ cStar.1 := (mem_finInterval.mp hcMem).1
  by_cases huA : e.1.1 < n - 1
  · by_cases hvC : 2 * n ≤ e.2.1
    · -- Case e ∈ A × C: B \ S has ≥ 3 ≥ 2 elements strictly inside (e.1, e.2)
      have hB_card : (finInterval (3 * n - 1) (n - 1) (2 * n)).card = n + 1 := by
        rw [card_finInterval (by omega) (by omega)]
        omega
      obtain ⟨b₁, b₂, hb₁M, hb₁O, hb₂M, hb₂O, hb₁₂⟩ :=
        exists_two_lt_not_mem (T := finInterval (3 * n - 1) (n - 1) (2 * n))
          (S := S) (by rw [hB_card]; omega)
      have hb₁_lo : n - 1 ≤ b₁.1 := (mem_finInterval.mp hb₁M).1
      have hb₂_hi : b₂.1 < 2 * n := (mem_finInterval.mp hb₂M).2
      have hlt1 : e.1 < b₁ := Fin.lt_def.mpr (by omega)
      have hlt2 : b₂ < e.2 := Fin.lt_def.mpr (by omega)
      exact hSafe.2.2 b₁ hb₁O b₂ hb₂O hb₁₂ (Or.inl ⟨hlt1, hlt2⟩)
    · -- Case e ∈ A × B: [0, e.2.1] \ S has ≥ 2 elements
      have hP_card : (finInterval (3 * n - 1) 0 (e.2.1 + 1)).card = e.2.1 + 1 := by
        have hv_lt : e.2.1 < 3 * n - 1 := e.2.2
        rw [card_finInterval (by omega) (by omega)]
        omega
      obtain ⟨w₁, w₂, hw₁M, hw₁O, hw₂M, hw₂O, hw₁₂⟩ :=
        exists_two_lt_not_mem (T := finInterval (3 * n - 1) 0 (e.2.1 + 1))
          (S := S) (by rw [hP_card]; omega)
      by_cases hw₁_lt : w₁ < e.1
      · have hc_gt : e.2 < cStar := Fin.lt_def.mpr (by omega)
        have hwc : w₁ < cStar := lt_trans hw₁_lt (lt_trans hlt hc_gt)
        exact hSafe.2.2 w₁ hw₁O cStar hcOut hwc (Or.inr ⟨hw₁_lt, hc_gt⟩)
      · have hw₁_ne : w₁ ≠ e.1 := fun h => hw₁O (h ▸ hSafe.1)
        have hw₁_gt : e.1 < w₁ := lt_of_le_of_ne (not_lt.mp hw₁_lt) hw₁_ne.symm
        have hw₂_le : w₂.1 ≤ e.2.1 := by
          have hlt' := (mem_finInterval.mp hw₂M).2
          omega
        have hw₂_ne : w₂ ≠ e.2 := fun h => hw₂O (h ▸ hSafe.2.1)
        have hw₂_lt : w₂ < e.2 := lt_of_le_of_ne (Fin.le_def.mpr hw₂_le) hw₂_ne
        exact hSafe.2.2 w₁ hw₁O w₂ hw₂O hw₁₂ (Or.inl ⟨hw₁_gt, hw₂_lt⟩)
  · by_cases hvC : 2 * n ≤ e.2.1
    · -- Case e ∈ B × C: [e.1.1, 3n - 2] \ S has ≥ 2 elements
      have hQ_card : (finInterval (3 * n - 1) e.1.1 (3 * n - 1)).card = (3 * n - 1) - e.1.1 := by
        have hu_lt : e.1.1 < 3 * n - 1 := e.1.2
        rw [card_finInterval (by omega) (le_refl _)]
      obtain ⟨w₁, w₂, hw₁M, hw₁O, hw₂M, hw₂O, hw₁₂⟩ :=
        exists_two_lt_not_mem (T := finInterval (3 * n - 1) e.1.1 (3 * n - 1))
          (S := S) (by rw [hQ_card]; omega)
      by_cases hw₂_gt : e.2 < w₂
      · have ha_lt_e1 : aStar < e.1 := Fin.lt_def.mpr (by omega)
        have haw : aStar < w₂ := lt_trans ha_lt_e1 (lt_trans hlt hw₂_gt)
        exact hSafe.2.2 aStar haOut w₂ hw₂O haw (Or.inr ⟨ha_lt_e1, hw₂_gt⟩)
      · have hw₂_ne : w₂ ≠ e.2 := fun h => hw₂O (h ▸ hSafe.2.1)
        have hw₂_lt : w₂ < e.2 := lt_of_le_of_ne (not_lt.mp hw₂_gt) hw₂_ne
        have hw₁_ge : e.1.1 ≤ w₁.1 := (mem_finInterval.mp hw₁M).1
        have hw₁_ne : w₁ ≠ e.1 := fun h => hw₁O (h ▸ hSafe.1)
        have hw₁_gt : e.1 < w₁ := lt_of_le_of_ne (Fin.le_def.mpr hw₁_ge) hw₁_ne.symm
        exact hSafe.2.2 w₁ hw₁O w₂ hw₂O hw₁₂ (Or.inl ⟨hw₁_gt, hw₂_lt⟩)
    · -- Case e ∈ B × B: (aStar, cStar) encloses e
      have ha_lt_e1 : aStar < e.1 := Fin.lt_def.mpr (by omega)
      have hc_gt_e2 : e.2 < cStar := Fin.lt_def.mpr (by omega)
      exact hSafe.2.2 aStar haOut cStar hcOut (lt_trans ha_lt_e1 (lt_trans hlt hc_gt_e2))
        (Or.inr ⟨ha_lt_e1, hc_gt_e2⟩)

/-- **Polarized Linear-Horizon Obstruction Theorem**: on `polarColoring n` ($n \ge 3$), for every
subset `S` with `S.card ≤ n - 2`, any safe `false`-matching `M_R` and safe `true`-matching `M_B` in
`S` satisfy `2 * (M_R.card + M_B.card) ≤ S.card` (forcing strict failure of the diagonal
safe-reduction threshold `S.card ≤ min (M_R.card + 2 * M_B.card) (2 * M_R.card + M_B.card)`
whenever `S` is non-empty). -/
theorem polarized_safe_horizon_obstruction {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (Fin (3 * n - 1))} (hS : S.card ≤ n - 2)
    {M_R M_B : Finset (Fin (3 * n - 1) × Fin (3 * n - 1))}
    (hNN_R : IsNonNestedMatching M_R) (hNN_B : IsNonNestedMatching M_B)
    (hSafe_R : ∀ e ∈ M_R, IsSafeEdge S e ∧ polarColoring n e = false)
    (hSafe_B : ∀ e ∈ M_B, IsSafeEdge S e ∧ polarColoring n e = true) :
    2 * (M_R.card + M_B.card) ≤ S.card :=
  by
  let SA : Finset (Fin (3 * n - 1)) := S.filter (fun x => x.1 < n - 1)
  let SC : Finset (Fin (3 * n - 1)) := S.filter (fun x => 2 * n ≤ x.1)
  have hR_in_SA : ∀ e ∈ M_R, e.1 ∈ SA ∧ e.2 ∈ SA := by
    intro e he
    have hlt : e.1 < e.2 := hNN_R.1.1 e he
    obtain ⟨hs, hcol⟩ := hSafe_R e he
    rcases isSafeEdge_polar_blocks hn hS hlt hs with hvA | huC
    · have huA : e.1.1 < n - 1 := lt_trans hlt hvA
      exact ⟨Finset.mem_filter.mpr ⟨hs.1, huA⟩, Finset.mem_filter.mpr ⟨hs.2.1, hvA⟩⟩
    · have hlt' : e.1.1 < e.2.1 := hlt
      have h1 : ¬ (e.1.1 < n - 1 ∧ e.2.1 < 2 * n) := by omega
      have h2 : n - 1 ≤ e.1.1 ∧ 2 * n ≤ e.2.1 := ⟨by omega, by omega⟩
      simp [polarColoring, h1, h2] at hcol
  have hB_in_SC : ∀ e ∈ M_B, e.1 ∈ SC ∧ e.2 ∈ SC := by
    intro e he
    have hlt : e.1 < e.2 := hNN_B.1.1 e he
    obtain ⟨hs, hcol⟩ := hSafe_B e he
    rcases isSafeEdge_polar_blocks hn hS hlt hs with hvA | huC
    · have hlt' : e.1.1 < e.2.1 := hlt
      have h1 : e.1.1 < n - 1 ∧ e.2.1 < 2 * n := ⟨by omega, by omega⟩
      simp [polarColoring, h1] at hcol
    · have hvC : 2 * n ≤ e.2.1 := le_trans huC (le_of_lt hlt)
      exact ⟨Finset.mem_filter.mpr ⟨hs.1, huC⟩, Finset.mem_filter.mpr ⟨hs.2.1, hvC⟩⟩
  have hleR : 2 * M_R.card ≤ SA.card := two_mul_card_le_of_endpoints_mem hNN_R.1 hR_in_SA
  have hleB : 2 * M_B.card ≤ SC.card := two_mul_card_le_of_endpoints_mem hNN_B.1 hB_in_SC
  have hdisj : Disjoint SA SC := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    have hA := (Finset.mem_filter.mp hxA).2
    have hC := (Finset.mem_filter.mp hxC).2
    omega
  have hsub : SA ∪ SC ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxC
    · exact (Finset.mem_filter.mp hxA).1
    · exact (Finset.mem_filter.mp hxC).1
  have hcardU : SA.card + SC.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

end Arxiv.«2511.02892»
