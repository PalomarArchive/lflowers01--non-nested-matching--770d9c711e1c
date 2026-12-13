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

public import NonNestedMatching.Foundations

/-!
# Order-reversal symmetry, safe-subset deletion, and off-diagonal-to-diagonal lifting

Provides:
1. Order-reversal involution `revFin` / `revEdge` and upper-triangular colouring reversal
   `revColoring`.
2. Safe-edge predicate `IsSafeEdge S e`, disjoint union lemma `IsNonNestedMatching.union_of_safe`,
   and the general `safe_subset_reduction` principle.
3. Contiguous prefix (`contigPrefix`) and single-hole prefix (`singleHolePrefix`) cardinality and
   safe-edge lemmas.
4. The general Off-Diagonal-to-Diagonal Lifting Principle (`hasNonNestedRamsey_of_row`), which
   deduces `HasNonNestedRamsey (2 * k + 2 * l - (r + 1)) k l` (and hence
   `HasMonoNonNestedMatching (4 * n - (r + 1)) n`) from row `r`.
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-- Symmetry of `Nested`. -/
theorem Nested.symm {α : Type*} [LinearOrder α] {e f : α × α} (h : Nested e f) : Nested f e :=
  Or.symm h

/-! ## 1. Order-reversal symmetry on `Fin m` -/

/-- Order-reversing involution `x ↦ m - 1 - x` on `Fin m`. -/
def revFin {m : ℕ} (x : Fin m) : Fin m :=
  ⟨m - 1 - x.1, by omega⟩

theorem revFin_involutive {m : ℕ} (x : Fin m) : revFin (revFin x) = x := by
  ext
  simp [revFin]
  omega

theorem revFin_injective {m : ℕ} : Function.Injective (@revFin m) :=
  Function.Involutive.injective revFin_involutive

theorem revFin_lt_iff {m : ℕ} {x y : Fin m} : revFin x < revFin y ↔ y < x := by
  simp only [Fin.lt_def, revFin]
  omega

/-- Reversed upper-triangular edge `(u, v) ↦ (m - 1 - v, m - 1 - u)`. -/
def revEdge {m : ℕ} (e : Fin m × Fin m) : Fin m × Fin m :=
  (revFin e.2, revFin e.1)

theorem revEdge_involutive {m : ℕ} (e : Fin m × Fin m) : revEdge (revEdge e) = e := by
  cases e
  simp [revEdge, revFin_involutive]

theorem revEdge_injective {m : ℕ} : Function.Injective (@revEdge m) :=
  Function.Involutive.injective revEdge_involutive

theorem nested_revEdge_iff {m : ℕ} (e f : Fin m × Fin m) :
    Nested (revEdge e) (revEdge f) ↔ Nested e f := by
  simp only [Nested, revEdge, revFin_lt_iff]
  tauto

/-- Reversing all edges preserves cardinality and `IsNonNestedMatching`. -/
theorem IsNonNestedMatching.image_revEdge {m : ℕ} {M : Finset (Fin m × Fin m)}
    (hNN : IsNonNestedMatching M) :
    (M.image revEdge).card = M.card ∧ IsNonNestedMatching (M.image revEdge) := by
  rcases hNN with ⟨hM, hNoNest⟩
  refine ⟨Finset.card_image_of_injective M revEdge_injective, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact revFin_lt_iff.mpr (hM.1 p hp)
  · intro e he f hf hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    have hpq : p ≠ q := fun h => hne (congrArg revEdge h)
    obtain ⟨h11, h12, h21, h22⟩ := hM.2 p hp q hq hpq
    exact ⟨revFin_injective.ne h22, revFin_injective.ne h21,
      revFin_injective.ne h12, revFin_injective.ne h11⟩
  · intro e he f hf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    rw [nested_revEdge_iff]
    exact hNoNest p hp q hq

/-- Reversed colouring querying the upper triangle via `revEdge`. -/
def revColoring {m : ℕ} (c : Fin m × Fin m → Bool) : Fin m × Fin m → Bool :=
  fun e => c (revEdge e)

/-! ## 2. Safe-subset deletion and union -/

/-- An edge `e` with both endpoints in `S` is *safe* if it does not nest with any upper-triangular
edge whose endpoints both lie outside `S`. -/
def IsSafeEdge {m : ℕ} (S : Finset (Fin m)) (e : Fin m × Fin m) : Prop :=
  e.1 ∈ S ∧ e.2 ∈ S ∧ ∀ x ∉ S, ∀ y ∉ S, x < y → ¬ Nested e (x, y)

instance {m : ℕ} (S : Finset (Fin m)) (e : Fin m × Fin m) : Decidable (IsSafeEdge S e) := by
  unfold IsSafeEdge; infer_instance

/-- Union of a safe non-nested matching inside `S` and a non-nested matching outside `S`. -/
theorem IsNonNestedMatching.union_of_safe {m : ℕ} {S : Finset (Fin m)}
    {M₁ M₂ : Finset (Fin m × Fin m)}
    (hNN₁ : IsNonNestedMatching M₁) (hNN₂ : IsNonNestedMatching M₂)
    (hSafe₁ : ∀ e ∈ M₁, IsSafeEdge S e) (hOut₂ : ∀ f ∈ M₂, f.1 ∉ S ∧ f.2 ∉ S) :
    (M₁ ∪ M₂).card = M₁.card + M₂.card ∧ IsNonNestedMatching (M₁ ∪ M₂) := by
  have hdisj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (hOut₂ e he2).1 (hSafe₁ e he1).1
  refine ⟨Finset.card_union_of_disjoint hdisj, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · exact hNN₁.1.1 e he1
    · exact hNN₂.1.1 e he2
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact hNN₁.1.2 e he1 f hf1 hne
    · have hs := hSafe₁ e he1
      have ho := hOut₂ f hf2
      exact ⟨fun h => ho.1 (h ▸ hs.1), fun h => ho.2 (h ▸ hs.1),
        fun h => ho.1 (h ▸ hs.2.1), fun h => ho.2 (h ▸ hs.2.1)⟩
    · have ho := hOut₂ e he2
      have hs := hSafe₁ f hf1
      exact ⟨fun h => ho.1 (h.symm ▸ hs.1), fun h => ho.1 (h.symm ▸ hs.2.1),
        fun h => ho.2 (h.symm ▸ hs.1), fun h => ho.2 (h.symm ▸ hs.2.1)⟩
    · exact hNN₂.1.2 e he2 f hf2 hne
  · intro e he f hf
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact hNN₁.2 e he1 f hf1
    · exact (hSafe₁ e he1).2.2 f.1 (hOut₂ f hf2).1 f.2 (hOut₂ f hf2).2 (hNN₂.1.1 f hf2)
    · intro hnest
      exact (hSafe₁ f hf1).2.2 e.1 (hOut₂ e he2).1 e.2 (hOut₂ e he2).2 (hNN₂.1.1 e he2) hnest.symm
    · exact hNN₂.2 e he2 f hf2

/-- General safe `(a, b)`-reduction: if `S` contains both a safe `false`-matching of size `a` and
a safe `true`-matching of size `b`, and `(Sᶜ).card` satisfies `HasNonNestedRamsey _ (k - a) (n - b)`,
then `c` satisfies the `(k, n)` Ramsey conclusion on `Fin m`. -/
theorem safe_subset_reduction {m m' k n a b : ℕ} {c : Fin m × Fin m → Bool}
    (S : Finset (Fin m)) (hm' : (Sᶜ).card = m') (ha : a ≤ k) (hb : b ≤ n)
    (hRem : HasNonNestedRamsey m' (k - a) (n - b))
    (hRed : ∃ M_R : Finset (Fin m × Fin m),
      M_R.card = a ∧ IsNonNestedMatching M_R ∧
        (∀ e ∈ M_R, IsSafeEdge S e) ∧ ∀ e ∈ M_R, c e = false)
    (hBlue : ∃ M_B : Finset (Fin m × Fin m),
      M_B.card = b ∧ IsNonNestedMatching M_B ∧
        (∀ e ∈ M_B, IsSafeEdge S e) ∧ ∀ e ∈ M_B, c e = true) :
    (∃ M : Finset (Fin m × Fin m),
      M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
    (∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true) := by
  obtain ⟨emb, hemb, hemb_mem, _⟩ := exists_strictMono_finset (Sᶜ : Finset (Fin m)) hm'
  have hemb_out : ∀ i : Fin m', emb i ∉ S := fun i => Finset.mem_compl.mp (hemb_mem i)
  rcases hRem (fun p => c (emb p.1, emb p.2)) with
      ⟨M₂, hcard₂, hNN₂, hcol₂⟩ | ⟨M₂, hcard₂, hNN₂, hcol₂⟩
  · obtain ⟨M_R, hcard₁, hNN₁, hSafe₁, hcol₁⟩ := hRed
    obtain ⟨hcLift, hNNLift⟩ := hNN₂.image_strictMono hemb
    let M₂' := M₂.image (fun p => (emb p.1, emb p.2))
    have hOut₂' : ∀ f ∈ M₂', f.1 ∉ S ∧ f.2 ∉ S := by
      intro f hf
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
      exact ⟨hemb_out p.1, hemb_out p.2⟩
    obtain ⟨hcU, hNNU⟩ := hNN₁.union_of_safe hNNLift hSafe₁ hOut₂'
    refine Or.inl ⟨M_R ∪ M₂', ?_, hNNU, ?_⟩
    · rw [hcU, hcard₁, hcLift, hcard₂]
      omega
    · intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · exact hcol₁ e he1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he2
        exact hcol₂ p hp
  · obtain ⟨M_B, hcard₁, hNN₁, hSafe₁, hcol₁⟩ := hBlue
    obtain ⟨hcLift, hNNLift⟩ := hNN₂.image_strictMono hemb
    let M₂' := M₂.image (fun p => (emb p.1, emb p.2))
    have hOut₂' : ∀ f ∈ M₂', f.1 ∉ S ∧ f.2 ∉ S := by
      intro f hf
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
      exact ⟨hemb_out p.1, hemb_out p.2⟩
    obtain ⟨hcU, hNNU⟩ := hNN₁.union_of_safe hNNLift hSafe₁ hOut₂'
    refine Or.inr ⟨M_B ∪ M₂', ?_, hNNU, ?_⟩
    · rw [hcU, hcard₁, hcLift, hcard₂]
      omega
    · intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · exact hcol₁ e he1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he2
        exact hcol₂ p hp

/-! ## 3. Contiguous and single-hole prefixes -/

/-- Contiguous prefix `{0, ..., s - 1}` in `Fin m`. -/
def contigPrefix (m s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x : Fin m => x.1 < s)

theorem mem_contigPrefix {m s : ℕ} {x : Fin m} : x ∈ contigPrefix m s ↔ x.1 < s := by
  simp [contigPrefix]

theorem card_compl_contigPrefix {m s : ℕ} (hs : s ≤ m) :
    ((contigPrefix m s)ᶜ).card = m - s := by
  have hcard : (contigPrefix m s).card = s := by
    let f : {k // k ∈ Finset.range s} → Fin m := fun ⟨k, hk⟩ =>
      ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hs⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨a, _⟩ ⟨b, _⟩ hab
      exact Subtype.ext (Fin.mk.inj hab)
    have heq : contigPrefix m s = (Finset.range s).attach.image f := by
      ext x
      simp only [mem_contigPrefix, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · intro hx
        exact ⟨⟨x.1, Finset.mem_range.mpr hx⟩, Fin.ext rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        exact Finset.mem_range.mp hk
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_attach, Finset.card_range]
  rw [Finset.card_compl, Fintype.card_fin, hcard]

theorem isSafeEdge_contigPrefix {m s : ℕ} {e : Fin m × Fin m}
    (he1 : e.1.1 < s) (he2 : e.2.1 < s) :
    IsSafeEdge (contigPrefix m s) e := by
  refine ⟨mem_contigPrefix.mpr he1, mem_contigPrefix.mpr he2, fun x hx y hy hxy hnest => ?_⟩
  rw [mem_contigPrefix, not_lt] at hx hy
  rcases hnest with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.lt_def] at h1 h2 hxy <;> omega

/-- Single-hole prefix `{x ≤ s | x ≠ p}` in `Fin m` (`1 ≤ p ≤ s < m`). -/
def singleHolePrefix (m s p : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x : Fin m => x.1 ≤ s ∧ x.1 ≠ p)

theorem mem_singleHolePrefix {m s p : ℕ} {x : Fin m} :
    x ∈ singleHolePrefix m s p ↔ x.1 ≤ s ∧ x.1 ≠ p := by
  simp [singleHolePrefix]

theorem card_compl_singleHolePrefix {m s p : ℕ} (hp : p ≤ s) (hs : s < m) :
    ((singleHolePrefix m s p)ᶜ).card = m - s := by
  have hcard : (singleHolePrefix m s p).card = s := by
    let T : Finset ℕ := (Finset.range (s + 1)).erase p
    let f : {k // k ∈ T} → Fin m := fun ⟨k, hk⟩ =>
      ⟨k, by have hr := Finset.mem_range.mp (Finset.mem_of_mem_erase hk); omega⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨a, _⟩ ⟨b, _⟩ hab
      exact Subtype.ext (Fin.mk.inj hab)
    have heq : singleHolePrefix m s p = T.attach.image f := by
      ext x
      simp only [mem_singleHolePrefix, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨hle, hne⟩
        have hxT : x.1 ∈ T := Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩
        exact ⟨⟨x.1, hxT⟩, Fin.ext rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hk
        have hlt := Finset.mem_range.mp hr
        dsimp [f]
        exact ⟨by omega, hne⟩
    have hp_mem : p ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_attach,
      Finset.card_erase_of_mem hp_mem, Finset.card_range]
    omega
  rw [Finset.card_compl, Fintype.card_fin, hcard]

theorem isSafeEdge_singleHolePrefix {m s p : ℕ} {e : Fin m × Fin m}
    (hp : p ≤ s) (hu : e.1.1 < p) (hv : e.2.1 ≤ s) (hvp : e.2.1 ≠ p) :
    IsSafeEdge (singleHolePrefix m s p) e := by
  have hup : e.1.1 ≠ p := by omega
  have hus : e.1.1 ≤ s := by omega
  refine ⟨mem_singleHolePrefix.mpr ⟨hus, hup⟩, mem_singleHolePrefix.mpr ⟨hv, hvp⟩,
    fun x hx y hy hxy hnest => ?_⟩
  rw [mem_singleHolePrefix] at hx hy
  have hx' : s < x.1 ∨ x.1 = p := by
    by_cases hxs : x.1 ≤ s
    · right; by_contra hxp; exact hx ⟨hxs, hxp⟩
    · left; omega
  have hy' : s < y.1 ∨ y.1 = p := by
    by_cases hys : y.1 ≤ s
    · right; by_contra hyp; exact hy ⟨hys, hyp⟩
    · left; omega
  simp only [Fin.lt_def] at hxy
  rcases hnest with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.lt_def] at h1 h2 <;> omega

/-! ## 4. Off-Diagonal-to-Diagonal Lifting Principle -/

/-- Singleton non-nested matching helper. -/
theorem isNonNestedMatching_singleton {α : Type*} [LinearOrder α] {e : α × α} (h : e.1 < e.2) :
    IsNonNestedMatching ({e} : Finset (α × α)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact h
  · intro f hf g hg hne
    rw [Finset.mem_singleton.mp hf, Finset.mem_singleton.mp hg] at hne
    exact absurd rfl hne
  · intro f hf g hg hnest
    rw [Finset.mem_singleton.mp hf, Finset.mem_singleton.mp hg] at hnest
    rcases hnest with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ h1

/-- Empty non-nested matching helper. -/
theorem isNonNestedMatching_empty {α : Type*} [LinearOrder α] :
    IsNonNestedMatching (∅ : Finset (α × α)) :=
  ⟨⟨by simp, by simp⟩, by simp⟩

/-- **Off-Diagonal-to-Diagonal Lifting Principle**: if `HasNonNestedRamsey (2 * n + r - 1) r n`
holds for a fixed `r ≥ 1` and every `n ≥ r`, then `HasNonNestedRamsey (2 * k + 2 * l - (r + 1)) k l`
holds for every `k ≥ r` and `l ≥ r`. -/
theorem hasNonNestedRamsey_of_row {r : ℕ} (hr : 1 ≤ r)
    (hRow : ∀ n : ℕ, r ≤ n → HasNonNestedRamsey (2 * n + r - 1) r n) :
    ∀ s k l : ℕ, k + l = s → r ≤ k → r ≤ l →
      HasNonNestedRamsey (2 * k + 2 * l - (r + 1)) k l := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hsum hk hl
    by_cases hkr : k = r
    · subst hkr
      have heq : 2 * k + 2 * l - (k + 1) = 2 * l + k - 1 := by omega
      rw [heq]
      exact hRow l hl
    · by_cases hlr : l = r
      · subst hlr
        have heq : 2 * k + 2 * l - (l + 1) = 2 * k + l - 1 := by omega
        rw [heq]
        exact (hRow k hk).symm
      · have hk_gt : r + 1 ≤ k := by omega
        have hl_gt : r + 1 ≤ l := by omega
        intro c
        let m : ℕ := 2 * k + 2 * l - (r + 1)
        have hm2 : 2 ≤ m := by omega
        let e₀ : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
        have he₀_lt : e₀.1 < e₀.2 := by simp [e₀, Fin.lt_def]
        have he₀_safe : IsSafeEdge (contigPrefix m 2) e₀ :=
          isSafeEdge_contigPrefix (by simp [e₀]) (by simp [e₀])
        have hcompl : ((contigPrefix m 2)ᶜ).card = m - 2 := card_compl_contigPrefix hm2
        cases hc₀ : c e₀ with
        | false =>
          have hm_rem : m - 2 = 2 * (k - 1) + 2 * l - (r + 1) := by omega
          have hRem : HasNonNestedRamsey (m - 2) (k - 1) l := by
            rw [hm_rem]
            exact ih ((k - 1) + l) (by omega) (k - 1) l rfl (by omega) hl
          exact safe_subset_reduction (contigPrefix m 2) hcompl (by omega) (Nat.zero_le l)
            (by simpa using hRem)
            ⟨{e₀}, Finset.card_singleton e₀, isNonNestedMatching_singleton he₀_lt,
              fun e he => (Finset.mem_singleton.mp he) ▸ he₀_safe,
              fun e he => (Finset.mem_singleton.mp he) ▸ hc₀⟩
            ⟨∅, rfl, isNonNestedMatching_empty, by simp, by simp⟩
        | true =>
          have hm_rem : m - 2 = 2 * k + 2 * (l - 1) - (r + 1) := by omega
          have hRem : HasNonNestedRamsey (m - 2) k (l - 1) := by
            rw [hm_rem]
            exact ih (k + (l - 1)) (by omega) k (l - 1) rfl hk (by omega)
          exact safe_subset_reduction (contigPrefix m 2) hcompl (Nat.zero_le k) (by omega)
            (by simpa using hRem)
            ⟨∅, rfl, isNonNestedMatching_empty, by simp, by simp⟩
            ⟨{e₀}, Finset.card_singleton e₀, isNonNestedMatching_singleton he₀_lt,
              fun e he => (Finset.mem_singleton.mp he) ▸ he₀_safe,
              fun e he => (Finset.mem_singleton.mp he) ▸ hc₀⟩

/-- Diagonal specialization of `hasNonNestedRamsey_of_row`. -/
theorem hasMonoNonNestedMatching_of_row {r : ℕ} (hr : 1 ≤ r)
    (hRow : ∀ n : ℕ, r ≤ n → HasNonNestedRamsey (2 * n + r - 1) r n)
    (n : ℕ) (hn : r ≤ n) :
    HasMonoNonNestedMatching (4 * n - (r + 1)) n := by
  rw [hasMonoNonNestedMatching_iff_diag]
  have heq : 4 * n - (r + 1) = 2 * n + 2 * n - (r + 1) := by omega
  rw [heq]
  exact hasNonNestedRamsey_of_row hr hRow (n + n) n n rfl hn hn

end Arxiv.«2511.02892»
