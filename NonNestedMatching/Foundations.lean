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

public import NonNestedMatching.Defs

/-!
# Shared structural characterizations, order liftings, and general lower bounds

Provides the foundational lemmas shared across all `Solution` submodules:
1. Sorted-endpoint characterizations of `IsNonNestedMatching`.
2. Strict-monotone order-embedding lifting of non-nested matchings.
3. Diagonal/off-diagonal bridge, colour-flip symmetry, and vertex-count monotonicity.
4. General Cockayne–Lorimer lower bounds for both `HasNonNestedRamsey m k n`
   (`m < 2 * n + k - 1`) and `HasMonoNonNestedMatching m n` (`m < 3 * n - 1`).
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-- Empty matching witnesses `n = 0` on every vertex count `m`. -/
theorem hasMonoNonNestedMatching_zero (m : ℕ) : HasMonoNonNestedMatching m 0 := by
  intro _
  refine ⟨∅, rfl, ?_, true, ?_⟩
  · exact ⟨⟨by simp, by simp⟩, by simp⟩
  · simp

/-- Diagonal specialization of `HasNonNestedRamsey`. -/
theorem hasMonoNonNestedMatching_iff_diag (m n : ℕ) :
    HasMonoNonNestedMatching m n ↔ HasNonNestedRamsey m n n := by
  constructor
  · intro h c
    obtain ⟨M, hcard, hNN, b, hb⟩ := h c
    cases b with
    | false => exact Or.inl ⟨M, hcard, hNN, hb⟩
    | true => exact Or.inr ⟨M, hcard, hNN, hb⟩
  · intro h c
    rcases h c with ⟨M, hcard, hNN, hb⟩ | ⟨M, hcard, hNN, hb⟩
    · exact ⟨M, hcard, hNN, false, hb⟩
    · exact ⟨M, hcard, hNN, true, hb⟩

/-- Colour-flip symmetry of `HasNonNestedRamsey`. -/
theorem HasNonNestedRamsey.symm {m k n : ℕ} (h : HasNonNestedRamsey m k n) :
    HasNonNestedRamsey m n k := by
  intro c
  rcases h (fun e => !(c e)) with ⟨M, hcard, hNN, hb⟩ | ⟨M, hcard, hNN, hb⟩
  · refine Or.inr ⟨M, hcard, hNN, fun e he => ?_⟩
    have hce := hb e he
    cases hval : c e <;> simp_all
  · refine Or.inl ⟨M, hcard, hNN, fun e he => ?_⟩
    have hce := hb e he
    cases hval : c e <;> simp_all

theorem hasNonNestedRamsey_symm (m k n : ℕ) :
    HasNonNestedRamsey m k n ↔ HasNonNestedRamsey m n k :=
  ⟨HasNonNestedRamsey.symm, HasNonNestedRamsey.symm⟩

/-- A matching is non-nested iff ordering edges by their left endpoints strictly orders their
right endpoints in the same direction. -/
theorem isNonNestedMatching_iff_right_strictMono {α : Type*} [LinearOrder α]
    (M : Finset (α × α)) :
    IsNonNestedMatching M ↔
      IsMatching M ∧ ∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 < f.2 := by
  constructor
  · rintro ⟨hM, hNN⟩
    refine ⟨hM, fun e he f hf hef => ?_⟩
    have hne : e ≠ f := fun h => ne_of_lt hef (congrArg Prod.fst h)
    have h2ne : e.2 ≠ f.2 := (hM.2 e he f hf hne).2.2.2
    rcases lt_trichotomy e.2 f.2 with hlt | heq | hgt
    · exact hlt
    · exact absurd heq h2ne
    · exact absurd (Or.inl ⟨hef, hgt⟩) (hNN e he f hf)
  · rintro ⟨hM, hmono⟩
    refine ⟨hM, fun e he f hf hnest => ?_⟩
    rcases hnest with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lt_asymm (hmono e he f hf h1) h2
    · exact lt_asymm (hmono f hf e he h1) h2

/-- Strict-monotone map preserves cardinality and `IsNonNestedMatching`. -/
theorem IsNonNestedMatching.image_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {M : Finset (α × α)} (hNN : IsNonNestedMatching M) :
    (M.image (fun p => (f p.1, f p.2))).card = M.card ∧
      IsNonNestedMatching (M.image (fun p => (f p.1, f p.2))) := by
  let g : α × α → β × β := fun p => (f p.1, f p.2)
  have hg_inj : Function.Injective g := by
    intro p q hpq
    exact Prod.ext (hf.injective (congrArg Prod.fst hpq)) (hf.injective (congrArg Prod.snd hpq))
  rw [isNonNestedMatching_iff_right_strictMono] at hNN ⊢
  rcases hNN with ⟨hM, hmono⟩
  refine ⟨Finset.card_image_of_injective M hg_inj, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hf (hM.1 p hp)
  · intro e he e' he' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he'
    have hpq : p ≠ q := fun h => hne (congrArg g h)
    obtain ⟨h11, h12, h21, h22⟩ := hM.2 p hp q hq hpq
    exact ⟨hf.injective.ne h11, hf.injective.ne h12, hf.injective.ne h21, hf.injective.ne h22⟩
  · intro e he e' he' hlt
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he'
    exact hf (hmono p hp q hq (hf.lt_iff_lt.mp hlt))

/-- Monotonicity of `HasNonNestedRamsey` in the host vertex count `m`. -/
theorem HasNonNestedRamsey.mono_m {m m' k n : ℕ} (hmm : m ≤ m') (h : HasNonNestedRamsey m k n) :
    HasNonNestedRamsey m' k n := by
  intro c
  let emb : Fin m → Fin m' := Fin.castLE hmm
  have hemb : StrictMono emb := fun _ _ hij => hij
  rcases h (fun e => c (emb e.1, emb e.2)) with ⟨M, hcard, hNN, hb⟩ | ⟨M, hcard, hNN, hb⟩
  · obtain ⟨hc', hNN'⟩ := hNN.image_strictMono hemb
    refine Or.inl ⟨M.image (fun p => (emb p.1, emb p.2)), hc'.trans hcard, hNN', ?_⟩
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hb p hp
  · obtain ⟨hc', hNN'⟩ := hNN.image_strictMono hemb
    refine Or.inr ⟨M.image (fun p => (emb p.1, emb p.2)), hc'.trans hcard, hNN', ?_⟩
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hb p hp

/-- Monotonicity of `HasMonoNonNestedMatching` in `m`. -/
theorem HasMonoNonNestedMatching.mono_m {m m' n : ℕ} (hmm : m ≤ m')
    (h : HasMonoNonNestedMatching m n) : HasMonoNonNestedMatching m' n := by
  rw [hasMonoNonNestedMatching_iff_diag] at h ⊢
  exact h.mono_m hmm

/-- Every nonempty finite set in a linear order has a least element. -/
private theorem exists_min_of_nonempty {α : Type*} [LinearOrder α] :
    ∀ {T : Finset α}, T.Nonempty → ∃ m ∈ T, ∀ x ∈ T, m ≤ x := by
  intro T
  refine Finset.induction_on T ?_ ?_
  · rintro ⟨x, hx⟩
    simp at hx
  · intro a s _ ih _
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hle⟩ := ih hs
      rcases le_total a m with ham | hma
      · refine ⟨a, Finset.mem_insert.mpr (Or.inl rfl), fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_rfl
        · exact le_trans ham (hle x hxs)
      · refine ⟨m, Finset.mem_insert.mpr (Or.inr hm), fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hma
        · exact hle x hxs
    · refine ⟨a, Finset.mem_insert.mpr (Or.inl rfl), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_rfl
      · exact absurd ⟨x, hxs⟩ hs

/-- Strict-monotone enumeration of any `k`-element `Finset` in a linear order. -/
theorem exists_strictMono_finset {α : Type*} [LinearOrder α] {k : ℕ} :
    ∀ (T : Finset α), T.card = k →
      ∃ u : Fin k → α, StrictMono u ∧ (∀ i, u i ∈ T) ∧ ∀ x ∈ T, ∃ i, u i = x := by
  induction k with
  | zero =>
    intro T hcard
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx => ?_⟩
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ k ih =>
    intro T hcard
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmin⟩ := exists_min_of_nonempty hne
    have hcard' : (T.erase m).card = k := by
      have hc := Finset.card_erase_of_mem hm
      omega
    obtain ⟨u', hu'_mono, hu'_mem, hu'_surj⟩ := ih (T.erase m) hcard'
    let u : Fin (k + 1) → α := fun i =>
      if _ : i.1 = 0 then m else u' ⟨i.1 - 1, by omega⟩
    have hu_zero : u ⟨0, by omega⟩ = m := by simp [u]
    have hu_succ : ∀ j : Fin k, u ⟨j.1 + 1, by omega⟩ = u' j := by
      intro j
      have hj0 : j.1 + 1 ≠ 0 := by omega
      simp only [u, hj0, ↓reduceDIte]
      exact congrArg u' (Fin.ext (show j.1 + 1 - 1 = j.1 by omega))
    have hm_lt : ∀ j : Fin k, m < u' j := by
      intro j
      obtain ⟨hne_m, hjT⟩ := Finset.mem_erase.mp (hu'_mem j)
      exact lt_of_le_of_ne (hmin (u' j) hjT) hne_m.symm
    refine ⟨u, ?_, ?_, ?_⟩
    · intro i j hij
      simp only [Fin.lt_def] at hij
      by_cases hi : i.1 = 0
      · have hj0 : j.1 ≠ 0 := by omega
        simp only [u, hi, hj0, ↓reduceDIte]
        exact hm_lt ⟨j.1 - 1, by omega⟩
      · have hj0 : j.1 ≠ 0 := by omega
        simp only [u, hi, hj0, ↓reduceDIte]
        have hlt' : (⟨i.1 - 1, by omega⟩ : Fin k) < ⟨j.1 - 1, by omega⟩ :=
          show i.1 - 1 < j.1 - 1 by omega
        exact hu'_mono hlt'
    · intro i
      by_cases hi : i.1 = 0
      · simp only [u, hi, ↓reduceDIte]
        exact hm
      · simp only [u, hi, ↓reduceDIte]
        exact Finset.mem_of_mem_erase (hu'_mem ⟨i.1 - 1, by omega⟩)
    · intro x hx
      by_cases hxm : x = m
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hu_zero, hxm]
      · obtain ⟨j, hj⟩ := hu'_surj x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        rw [hu_succ j, hj]

/-- Sorted-endpoint sequence parameterization of `IsNonNestedMatching`. -/
theorem card_and_isNonNestedMatching_iff_exists_strictMono {α : Type*} [LinearOrder α]
    (M : Finset (α × α)) (k : ℕ) :
    M.card = k ∧ IsNonNestedMatching M ↔
      ∃ u v : Fin k → α,
        StrictMono u ∧ StrictMono v ∧ (∀ i, u i < v i) ∧ (∀ i j, u i ≠ v j) ∧
          M = Finset.univ.image (fun i => (u i, v i)) := by
  constructor
  · rintro ⟨hcard, hNN⟩
    rw [isNonNestedMatching_iff_right_strictMono] at hNN
    rcases hNN with ⟨hM, hmono⟩
    let L : Finset α := M.image Prod.fst
    have hinj : Set.InjOn Prod.fst (M : Set (α × α)) := by
      intro e he f hf hef
      rw [Finset.mem_coe] at he hf
      by_contra hne
      exact (hM.2 e he f hf hne).1 hef
    have hL : L.card = k := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    obtain ⟨u, hu_mono, hu_mem, hu_surj⟩ := exists_strictMono_finset L hL
    have hex : ∀ i : Fin k, ∃ e, e ∈ M ∧ e.1 = u i := by
      intro i
      obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp (hu_mem i)
      exact ⟨e, heM, he1⟩
    let edge : Fin k → α × α := fun i => Classical.choose (hex i)
    have hedge_mem : ∀ i, edge i ∈ M := fun i => (Classical.choose_spec (hex i)).1
    have hedge_fst : ∀ i, (edge i).1 = u i := fun i => (Classical.choose_spec (hex i)).2
    let v : Fin k → α := fun i => (edge i).2
    have huv_eq : ∀ i, (u i, v i) = edge i := fun i => Prod.ext (hedge_fst i).symm rfl
    have hv_mono : StrictMono v := by
      intro i j hij
      have hu_lt : (edge i).1 < (edge j).1 := by
        rw [hedge_fst i, hedge_fst j]
        exact hu_mono hij
      exact hmono (edge i) (hedge_mem i) (edge j) (hedge_mem j) hu_lt
    have huv_lt : ∀ i, u i < v i := by
      intro i
      have hlt := hM.1 (edge i) (hedge_mem i)
      rwa [hedge_fst i] at hlt
    have hdisj : ∀ i j, u i ≠ v j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact ne_of_lt (huv_lt i)
      · have hne_edge : edge i ≠ edge j := by
          intro heq
          apply hij
          apply hu_mono.injective
          rw [← hedge_fst i, ← hedge_fst j, heq]
        have h12 := (hM.2 (edge i) (hedge_mem i) (edge j) (hedge_mem j) hne_edge).2.1
        rwa [hedge_fst i] at h12
    have hM_eq : M = Finset.univ.image (fun i => (u i, v i)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hp
        have hpL : p.1 ∈ L := Finset.mem_image_of_mem Prod.fst hp
        obtain ⟨i, hui⟩ := hu_surj p.1 hpL
        refine ⟨i, ?_⟩
        have hedge_eq : edge i = p := by
          by_contra hne
          exact (hM.2 (edge i) (hedge_mem i) p hp hne).1 ((hedge_fst i).trans hui)
        exact (huv_eq i).trans hedge_eq
      · rintro ⟨i, rfl⟩
        rw [huv_eq i]
        exact hedge_mem i
    exact ⟨u, v, hu_mono, hv_mono, huv_lt, hdisj, hM_eq⟩
  · rintro ⟨u, v, hu_mono, hv_mono, huv_lt, hdisj, rfl⟩
    let pair : Fin k → α × α := fun i => (u i, v i)
    have hpair_inj : Function.Injective pair := by
      intro i j hij
      exact hu_mono.injective (congrArg Prod.fst hij)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_fin]
    · rw [isNonNestedMatching_iff_right_strictMono]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact huv_lt i
      · intro e he f hf hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
        have hij : i ≠ j := fun h => hne (congrArg pair h)
        exact ⟨hu_mono.injective.ne hij, hdisj i j, (hdisj j i).symm, hv_mono.injective.ne hij⟩
      · intro e he f hf hef
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
        exact hv_mono (hu_mono.lt_iff_lt.mp hef)

/-- General off-diagonal Cockayne–Lorimer lower bound (`m < 2 * n + k - 1`). -/
theorem not_hasNonNestedRamsey_of_lt (k n m : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : m < 2 * n + k - 1) :
    ¬ HasNonNestedRamsey m k n := by
  intro hRamsey
  let c : Fin m × Fin m → Bool := fun e => decide (k - 1 ≤ e.1.1)
  rcases hRamsey c with ⟨M, hcard, hNN, hb⟩ | ⟨M, hcard, hNN, hb⟩
  · have hM : IsMatching M := hNN.1
    have hinj1 : Set.InjOn (fun e : Fin m × Fin m => e.1.1) (M : Set (Fin m × Fin m)) := by
      intro e he f hf hef
      rw [Finset.mem_coe] at he hf
      by_contra hne
      exact (hM.2 e he f hf hne).1 (Fin.ext hef)
    have hsub : M.image (fun e : Fin m × Fin m => e.1.1) ⊆ Finset.range (k - 1) := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have hce : decide (k - 1 ≤ e.1.1) = false := hb e he
      rw [decide_eq_false_iff_not, not_le] at hce
      exact Finset.mem_range.mpr hce
    have hle : (M.image (fun e : Fin m × Fin m => e.1.1)).card ≤ (Finset.range (k - 1)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj1, hcard, Finset.card_range] at hle
    omega
  · have hM : IsMatching M := hNN.1
    have hinj1 : Set.InjOn (fun e : Fin m × Fin m => e.1.1) (M : Set (Fin m × Fin m)) := by
      intro e he f hf hef
      rw [Finset.mem_coe] at he hf
      by_contra hne
      exact (hM.2 e he f hf hne).1 (Fin.ext hef)
    have hinj2 : Set.InjOn (fun e : Fin m × Fin m => e.2.1) (M : Set (Fin m × Fin m)) := by
      intro e he f hf hef
      rw [Finset.mem_coe] at he hf
      by_contra hne
      exact (hM.2 e he f hf hne).2.2.2 (Fin.ext hef)
    let L₁ : Finset ℕ := M.image (fun e : Fin m × Fin m => e.1.1)
    let L₂ : Finset ℕ := M.image (fun e : Fin m × Fin m => e.2.1)
    have hdisj : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp hx2
      have hef_fin : e.1 = f.2 := Fin.ext hfeq.symm
      by_cases hsame : e = f
      · subst hsame
        exact lt_irrefl e.1 (hef_fin ▸ hM.1 e he)
      · exact (hM.2 e he f hf hsame).2.1 hef_fin
    have hUcard : (L₁ ∪ L₂).card = n + n := by
      rw [Finset.card_union_of_disjoint hdisj]
      change (M.image _).card + (M.image _).card = n + n
      rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2, hcard]
    have hbounds : ∀ x ∈ L₁ ∪ L₂, k - 1 ≤ x ∧ x < m := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
        have hce : decide (k - 1 ≤ e.1.1) = true := hb e he
        exact ⟨of_decide_eq_true hce, e.1.2⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx2
        have hce : decide (k - 1 ≤ e.1.1) = true := hb e he
        have h1 : k - 1 ≤ e.1.1 := of_decide_eq_true hce
        have h12 : e.1.1 < e.2.1 := hM.1 e he
        exact ⟨by omega, e.2.2⟩
    let shift : ℕ → ℕ := fun x => x - (k - 1)
    have hshift_inj : Set.InjOn shift ((L₁ ∪ L₂ : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      have hxb := (hbounds x hx).1
      have hyb := (hbounds y hy).1
      dsimp [shift] at hxy
      omega
    have hshift_sub : (L₁ ∪ L₂).image shift ⊆ Finset.range (m - (k - 1)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hxb := hbounds x hx
      rw [Finset.mem_range]
      dsimp [shift]
      omega
    have hle : ((L₁ ∪ L₂).image shift).card ≤ (Finset.range (m - (k - 1))).card :=
      Finset.card_le_card hshift_sub
    rw [Finset.card_image_of_injOn hshift_inj, hUcard, Finset.card_range] at hle
    omega

/-- Lower-bound half of `IsLeast {m | HasNonNestedRamsey m k n} (2 * n + k - 1)`. -/
theorem two_mul_add_sub_one_mem_lowerBounds (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    2 * n + k - 1 ∈ lowerBounds {m | HasNonNestedRamsey m k n} := by
  intro m hm
  by_contra hlt
  exact not_hasNonNestedRamsey_of_lt k n m hk hn (not_le.mp hlt) hm

/-- General diagonal Cockayne–Lorimer lower bound (`m < 3 * n - 1`). -/
theorem not_hasMonoNonNestedMatching_of_lt (n m : ℕ) (hn : 1 ≤ n) (hm : m < 3 * n - 1) :
    ¬ HasMonoNonNestedMatching m n := by
  rw [hasMonoNonNestedMatching_iff_diag]
  have hm' : m < 2 * n + n - 1 := by omega
  exact not_hasNonNestedRamsey_of_lt n n m hn hn hm'

/-- Lower-bound half of `IsLeast {m | HasMonoNonNestedMatching m n} (3 * n - 1)`. -/
theorem three_mul_sub_one_mem_lowerBounds (n : ℕ) (hn : 1 ≤ n) :
    3 * n - 1 ∈ lowerBounds {m | HasMonoNonNestedMatching m n} := by
  intro m hm
  by_contra hlt
  exact not_hasMonoNonNestedMatching_of_lt n m hn (not_le.mp hlt) hm

end Arxiv.«2511.02892»
