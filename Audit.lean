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

public import Solution

/-!
# Meaning, non-vacuity, arithmetic-lock, and axiom audit for `NonNestedMatching` (`arXiv:2511.02892`)

Imports `Solution` (zero `sorry` declarations) and verifies:
1. Upstream's five unit/regression test theorems from `NonNestedMatching.lean`.
2. Upper-triangular colouring canonicalization for both `HasMonoNonNestedMatching` and
   `HasNonNestedRamsey`.
3. Non-vacuity and concrete arithmetic regression locks on `3 * n - 1`, `2 * n + k - 1`, `4 * n - 6`,
   and `max (3 * n - 1) (4 * n - 6)`.
4. `#print axioms` checks on all six `comparator.json` headline theorems and the companion
   obstruction theorem `polarized_safe_horizon_obstruction`.
-/

@[expose] public section

namespace NonNestedMatching

/-! ## 1. Upstream unit/regression tests -/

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
    IsLeast {m | HasMonoNonNestedMatching m 1} (3 * 1 - 1) :=
  ramsey_non_nested.variants.three_mul_sub_one_le_five 1 (by decide) (by decide)

/-! ## 2. Upper-triangular colouring canonicalization -/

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

/-- Values of `c` at pairs `(i, j)` with `¬ (i < j)` do not affect `HasNonNestedRamsey`. -/
theorem hasNonNestedRamsey_iff_upperTri (m k n : ℕ) :
    HasNonNestedRamsey m k n ↔
      ∀ c : Fin m × Fin m → Bool,
        (∀ e : Fin m × Fin m, ¬ e.1 < e.2 → c e = false) →
          (∃ M : Finset (Fin m × Fin m),
            M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
          (∃ M : Finset (Fin m × Fin m),
            M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true) := by
  constructor
  · intro h c _
    exact h c
  · intro h c
    rcases h (fun e => if e.1 < e.2 then c e else false) (fun _ hnot => by simp [hnot]) with
        ⟨M, hcard, hNN, hb⟩ | ⟨M, hcard, hNN, hb⟩
    · refine Or.inl ⟨M, hcard, hNN, fun e he => ?_⟩
      have hlt : e.1 < e.2 := hNN.1.1 e he
      simpa [hlt] using hb e he
    · refine Or.inr ⟨M, hcard, hNN, fun e he => ?_⟩
      have hlt : e.1 < e.2 := hNN.1.1 e he
      simpa [hlt] using hb e he

/-! ## 3. Concrete arithmetic & non-vacuity regression locks -/

theorem audit_concrete_diagonal_values :
    IsLeast {m | HasMonoNonNestedMatching m 1} 2 ∧
    IsLeast {m | HasMonoNonNestedMatching m 2} 5 ∧
    IsLeast {m | HasMonoNonNestedMatching m 3} 8 ∧
    IsLeast {m | HasMonoNonNestedMatching m 4} 11 ∧
    IsLeast {m | HasMonoNonNestedMatching m 5} 14 :=
  ⟨ramsey_non_nested.variants.three_mul_sub_one_le_five 1 (by decide) (by decide),
   ramsey_non_nested.variants.three_mul_sub_one_le_five 2 (by decide) (by decide),
   ramsey_non_nested.variants.three_mul_sub_one_le_five 3 (by decide) (by decide),
   ramsey_non_nested.variants.three_mul_sub_one_le_five 4 (by decide) (by decide),
   ramsey_non_nested.variants.three_mul_sub_one_le_five 5 (by decide) (by decide)⟩

theorem audit_concrete_offdiag_and_upper :
    IsLeast {m | HasNonNestedRamsey m 4 6} 15 ∧
    IsLeast {m | HasNonNestedRamsey m 5 6} 16 ∧
    HasMonoNonNestedMatching 18 6 ∧
    HasMonoNonNestedMatching 22 7 :=
  ⟨ramsey_non_nested_offdiag_four 6 (by decide),
   ramsey_non_nested_offdiag_five 6 (by decide),
   hasMonoNonNestedMatching_four_mul_sub_six 6 (by decide),
   hasMonoNonNestedMatching_four_mul_sub_six 7 (by decide)⟩

/-! ## 4. Transitive axiom audit -/

#print axioms ramsey_non_nested.variants.three_mul_sub_one_le_five
#print axioms ramsey_non_nested_offdiag_four
#print axioms ramsey_non_nested_offdiag_five
#print axioms ramsey_non_nested_offdiag_le_five
#print axioms hasMonoNonNestedMatching_four_mul_sub_six
#print axioms ramsey_non_nested_bounds
#print axioms polarized_safe_horizon_obstruction

end NonNestedMatching
