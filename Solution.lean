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

public import NonNestedMatching.Defs
public import NonNestedMatching.Foundations
public import NonNestedMatching.Lifting
public import NonNestedMatching.Obstruction
public import NonNestedMatching.CertEngine
public import NonNestedMatching.CertData
public import NonNestedMatching.SmallCerts
public import NonNestedMatching.OffDiagonal

/-!
# Solution root module for `NonNestedMatching` (`arXiv:2511.02892`)

Assembles and exports the shared definitions (`NonNestedMatching/Defs.lean`, adapted from
`FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean` at commit
`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`), companion theorems
(`polarized_safe_horizon_obstruction`, characterizations, and safe-subset reductions), and
complete `sorry`-free proofs of all six headline theorems in `Challenge.lean` / `comparator.json`.
-/

@[expose] public section

namespace NonNestedMatching

/-- Exact diagonal values $R_{\mathrm{nn}}(n) = 3n - 1$ for $1 \le n \le 5$
([Conjecture 2.5](https://arxiv.org/pdf/2210.10135v2#page=5) of Barát, Gyárfás and Tóth;
[Problem 1.1](https://arxiv.org/pdf/2511.02892v1#page=2) of Barát). -/
theorem ramsey_non_nested.variants.three_mul_sub_one_le_five (n : ℕ) (hn₁ : 1 ≤ n)
    (hn₅ : n ≤ 5) :
    IsLeast {m | HasMonoNonNestedMatching m n} (3 * n - 1) := by
  refine ⟨?_, three_mul_sub_one_mem_lowerBounds n hn₁⟩
  match n with
  | 0 => omega
  | 1 => exact hasMonoNonNestedMatching_one
  | 2 => exact hasMonoNonNestedMatching_two
  | 3 => exact hasMonoNonNestedMatching_three
  | 4 => exact hasMonoNonNestedMatching_four
  | 5 => exact hasMonoNonNestedMatching_five
  | _ + 6 => omega

/-- Exact off-diagonal Ramsey number $R^*(4, n) = 2n + 3$ for every $n \ge 4$, resolving the
$k = 4$ two-colour infinite family of
[Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and Tóth. -/
theorem ramsey_non_nested_offdiag_four (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {m | HasNonNestedRamsey m 4 n} (2 * n + 3) := by
  refine ⟨hasNonNestedRamsey_four n hn, ?_⟩
  have heq : 2 * n + 3 = 2 * n + 4 - 1 := by omega
  rw [heq]
  exact two_mul_add_sub_one_mem_lowerBounds 4 n (by decide) (by omega)

/-- Exact off-diagonal Ramsey number $R^*(5, n) = 2n + 4$ for every $n \ge 5$, resolving the
$k = 5$ two-colour infinite family of
[Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and Tóth. -/
theorem ramsey_non_nested_offdiag_five (n : ℕ) (hn : 5 ≤ n) :
    IsLeast {m | HasNonNestedRamsey m 5 n} (2 * n + 4) := by
  refine ⟨hasNonNestedRamsey_five n hn, ?_⟩
  have heq : 2 * n + 4 = 2 * n + 5 - 1 := by omega
  rw [heq]
  exact two_mul_add_sub_one_mem_lowerBounds 5 n (by decide) (by omega)

/-- Unified off-diagonal Ramsey formula $R^*(k, n) = 2n + k - 1$ for all $1 \le k \le 5$ and
$k \le n$ (two-colour specialization of
[Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and Tóth). -/
theorem ramsey_non_nested_offdiag_le_five (k n : ℕ) (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5)
    (hkn : k ≤ n) :
    IsLeast {m | HasNonNestedRamsey m k n} (2 * n + k - 1) := by
  refine ⟨?_, two_mul_add_sub_one_mem_lowerBounds k n hk₁ (le_trans hk₁ hkn)⟩
  match k with
  | 0 => omega
  | 1 => exact hasNonNestedRamsey_one n
  | 2 => exact hasNonNestedRamsey_two n hkn
  | 3 => exact hasNonNestedRamsey_three n hkn
  | 4 => exact hasNonNestedRamsey_four n hkn
  | 5 => exact hasNonNestedRamsey_five n hkn
  | _ + 6 => omega

/-- Every $2$-coloured ordered complete graph on $4n - 6$ vertices ($n \ge 5$) contains a
monochromatic non-nested matching of size $n$, improving the published $4n - 3$ bound of Barát,
Gyárfás and Tóth ([Theorem 2.18](https://arxiv.org/pdf/2210.10135v2#page=7)) and independently
proving the $4n - 6$ bound reported in
[arXiv:2512.15461v2](https://arxiv.org/pdf/2512.15461v2#page=14) (Section 3.2). -/
theorem hasMonoNonNestedMatching_four_mul_sub_six (n : ℕ) (hn : 5 ≤ n) :
    HasMonoNonNestedMatching (4 * n - 6) n :=
  hasMonoNonNestedMatching_four_mul_sub_six_aux n hn

/-- For every $n \ge 1$, the ordered non-nested matching Ramsey number satisfies the lower bound
$3n - 1$ and the upper bound $\max(3n - 1, 4n - 6)$ (exact for $1 \le n \le 5$ and at most
$4n - 6$ for all $n \ge 5$). -/
theorem ramsey_non_nested_bounds (n : ℕ) (hn : 1 ≤ n) :
    3 * n - 1 ∈ lowerBounds {m | HasMonoNonNestedMatching m n} ∧
      HasMonoNonNestedMatching (max (3 * n - 1) (4 * n - 6)) n := by
  refine ⟨three_mul_sub_one_mem_lowerBounds n hn, ?_⟩
  by_cases hn5 : 5 ≤ n
  · have hmax : max (3 * n - 1) (4 * n - 6) = 4 * n - 6 := max_eq_right (by omega)
    rw [hmax]
    exact hasMonoNonNestedMatching_four_mul_sub_six n hn5
  · have hmax : max (3 * n - 1) (4 * n - 6) = 3 * n - 1 := max_eq_left (by omega)
    rw [hmax]
    exact (ramsey_non_nested.variants.three_mul_sub_one_le_five n hn (by omega)).1

end NonNestedMatching
