/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Challenge
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Meaning, definitional-isomorphism, and lower-bound audit for `NonNestedMatching`

This module verifies:
1. Upstream's five unit/regression test theorems from `NonNestedMatching.lean`.
2. Upper-triangular colouring canonicalization and `n = 0` boundary behaviour.
3. Two equivalent sorted-endpoint characterizations of `IsNonNestedMatching`:
   - pairwise strict monotonicity of right endpoints with respect to left endpoints;
   - parameterization by strictly increasing endpoint sequences `u, v : Fin k → α`.
4. The general Cockayne–Lorimer / Barát–Gyárfás–Tóth lower bound:
   for all `n m : ℕ` with `1 ≤ n` and `m < 3 * n - 1`, `¬ HasMonoNonNestedMatching m n`.
5. `#print axioms` checks confirming only standard Lean axioms.
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-! ## 1. Upstream test theorems -/

/-- Two crossing edges form a non-nested matching. -/
theorem isNonNestedMatching_crossing :
    IsNonNestedMatching ({(0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- Two separated edges form a non-nested matching. -/
theorem isNonNestedMatching_separated :
    IsNonNestedMatching ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- Two nested edges do not form a non-nested matching. -/
theorem not_isNonNestedMatching_nested :
    ¬ IsNonNestedMatching ({(0, 3), (1, 2)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- Two edges with a common endpoint do not form a matching. -/
theorem not_isNonNestedMatching_common_endpoint :
    ¬ IsNonNestedMatching ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  decide

/-- For $n = 1$ the smallest $m$ is $2 = 3 \cdot 1 - 1$. -/
theorem ramsey_non_nested.variants.three_mul_sub_one_one :
    IsLeast {m | HasMonoNonNestedMatching m 1} (3 * 1 - 1) := by
  refine ⟨by decide, fun m hm => ?_⟩
  by_contra h
  interval_cases m
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

/-! ## 2. Boundary & colouring-domain locks -/

/-- Empty matching witnesses `n = 0` on every vertex count `m`. -/
theorem hasMonoNonNestedMatching_zero (m : ℕ) : HasMonoNonNestedMatching m 0 := by
  intro _
  refine ⟨∅, rfl, ?_, true, ?_⟩
  · exact ⟨⟨by simp, by simp⟩, by simp⟩
  · simp

/-- Values of `c` at pairs `(i, j)` with `¬ (i < j)` do not affect `HasMonoNonNestedMatching`. -/
theorem hasMonoNonNestedMatching_iff_upperTri (m n : ℕ) :
    HasMonoNonNestedMatching m n ↔
      ∀ c : Fin m × Fin m → Bool,
        (∀ e : Fin m × Fin m, ¬ e.1 < e.2 → c e = false) →
          ∃ M : Finset (Fin m × Fin m),
            M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b := by
  constructor
  · intro h c _
    exact h c
  · intro h c
    obtain ⟨M, hcard, hNN, b, hb⟩ :=
      h (fun e => if e.1 < e.2 then c e else false) (fun _ hnot => by simp [hnot])
    refine ⟨M, hcard, hNN, b, fun e he => ?_⟩
    have hlt : e.1 < e.2 := hNN.1.1 e he
    simpa [hlt] using hb e he

/-! ## 3. Sorted-endpoint characterizations of `IsNonNestedMatching` -/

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

/-- Sorted-endpoint parameterization: a finite set `M` of pairs is a non-nested matching of
cardinality `k` iff its edges are `(u i, v i)` for strictly increasing sequences `u, v : Fin k → α`
satisfying `u i < v i` and `u i ≠ v j` for all `i, j` (equivalently, all `2k` endpoints distinct
with sorted left endpoints `u_0 < ... < u_{k-1}` and sorted right endpoints
`v_0 < ... < v_{k-1}`). -/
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
    let iso : Fin k ≃o L := L.orderIsoOfFin hL
    let u : Fin k → α := fun i => (iso i).1
    have hu_mono : StrictMono u := fun _ _ hij => Subtype.coe_lt_coe.mpr (iso.strictMono hij)
    have hex : ∀ i : Fin k, ∃ e, e ∈ M ∧ e.1 = u i := by
      intro i
      obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp (iso i).2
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
        let i : Fin k := iso.symm ⟨p.1, hpL⟩
        refine ⟨i, ?_⟩
        have hui : u i = p.1 := congrArg Subtype.val (iso.apply_symm_apply ⟨p.1, hpL⟩)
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

/-! ## 4. General Cockayne–Lorimer lower bound (`m < 3 * n - 1`) -/

/-- General lower bound: if `1 ≤ n` and `m < 3 * n - 1`, partitioning `Fin m` into the first
`n - 1` vertices and the remaining `m - (n - 1) ≤ 2n - 1` vertices yields a `2`-colouring with
no monochromatic matching (and hence no monochromatic non-nested matching) of size `n`. -/
theorem not_hasMonoNonNestedMatching_of_lt (n m : ℕ) (hn : 1 ≤ n) (hm : m < 3 * n - 1) :
    ¬ HasMonoNonNestedMatching m n := by
  intro hMono
  let c : Fin m × Fin m → Bool := fun e => decide (n - 1 ≤ e.1.1)
  obtain ⟨M, hcard, hNN, b, hb⟩ := hMono c
  have hM : IsMatching M := hNN.1
  have hinj1 : Set.InjOn (fun e : Fin m × Fin m => e.1.1) (M : Set (Fin m × Fin m)) := by
    intro e he f hf hef
    rw [Finset.mem_coe] at he hf
    by_contra hne
    exact (hM.2 e he f hf hne).1 (Fin.ext hef)
  cases b with
  | false =>
    have hsub : M.image (fun e : Fin m × Fin m => e.1.1) ⊆ Finset.range (n - 1) := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have hce : decide (n - 1 ≤ e.1.1) = false := hb e he
      rw [decide_eq_false_iff_not, not_le] at hce
      exact Finset.mem_range.mpr hce
    have hle : (M.image (fun e : Fin m × Fin m => e.1.1)).card ≤ (Finset.range (n - 1)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj1, hcard, Finset.card_range] at hle
    omega
  | true =>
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
    have hbounds : ∀ x ∈ L₁ ∪ L₂, n - 1 ≤ x ∧ x < m := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
        have hce : decide (n - 1 ≤ e.1.1) = true := hb e he
        exact ⟨of_decide_eq_true hce, e.1.2⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx2
        have hce : decide (n - 1 ≤ e.1.1) = true := hb e he
        have h1 : n - 1 ≤ e.1.1 := of_decide_eq_true hce
        have h12 : e.1.1 < e.2.1 := hM.1 e he
        exact ⟨by omega, e.2.2⟩
    let shift : ℕ → ℕ := fun x => x - (n - 1)
    have hshift_inj : Set.InjOn shift ((L₁ ∪ L₂ : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      have hxb := (hbounds x hx).1
      have hyb := (hbounds y hy).1
      dsimp [shift] at hxy
      omega
    have hshift_sub : (L₁ ∪ L₂).image shift ⊆ Finset.range (m - (n - 1)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hxb := hbounds x hx
      rw [Finset.mem_range]
      dsimp [shift]
      omega
    have hle : ((L₁ ∪ L₂).image shift).card ≤ (Finset.range (m - (n - 1))).card :=
      Finset.card_le_card hshift_sub
    rw [Finset.card_image_of_injOn hshift_inj, hUcard, Finset.card_range] at hle
    omega

/-- Lower-bound half of `IsLeast {m | HasMonoNonNestedMatching m n} (3 * n - 1)`. -/
theorem three_mul_sub_one_mem_lowerBounds (n : ℕ) (hn : 1 ≤ n) :
    3 * n - 1 ∈ lowerBounds {m | HasMonoNonNestedMatching m n} := by
  intro m hm
  by_contra hlt
  exact not_hasMonoNonNestedMatching_of_lt n m hn (not_le.mp hlt) hm

/-- Arithmetic lock: for `1 ≤ n`, `3 * n - 1` in `ℕ` agrees with `3 * n - 1` in `ℤ`. -/
theorem three_mul_sub_one_coe_int (n : ℕ) (hn : 1 ≤ n) :
    ((3 * n - 1 : ℕ) : ℤ) = 3 * (n : ℤ) - 1 := by
  omega

/-! ## 5. Axiom checks -/

#print axioms isNonNestedMatching_crossing
#print axioms isNonNestedMatching_separated
#print axioms not_isNonNestedMatching_nested
#print axioms not_isNonNestedMatching_common_endpoint
#print axioms ramsey_non_nested.variants.three_mul_sub_one_one
#print axioms hasMonoNonNestedMatching_zero
#print axioms hasMonoNonNestedMatching_iff_upperTri
#print axioms isNonNestedMatching_iff_right_strictMono
#print axioms card_and_isNonNestedMatching_iff_exists_strictMono
#print axioms not_hasMonoNonNestedMatching_of_lt
#print axioms three_mul_sub_one_mem_lowerBounds
#print axioms three_mul_sub_one_coe_int

end Arxiv.«2511.02892»
