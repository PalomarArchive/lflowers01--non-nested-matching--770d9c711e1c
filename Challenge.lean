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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Monochromatic non-nested matchings in ordered complete graphs

Adapted from `google-deepmind/formal-conjectures` at pinned commit
`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`
(`FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean`, file commit
`a8dbfb69c8c69d5a7a776872f1b6d058790de5a6`): retains `Nested`, `IsMatching`,
`IsNonNestedMatching`, `HasMonoNonNestedMatching`, and their `Decidable` instances
token-for-token, replaces `FormalConjecturesUtil` with seven targeted `Mathlib.*` imports,
omits the open all-`n` declarations, adds the two-colour off-diagonal predicate
`HasNonNestedRamsey`, and states the six proved declarations audited by `comparator.json` (in canonical namespace `NonNestedMatching` in place of upstream `Arxiv.«2511.02892»` for `lean4export`/`comparator` compatibility).

Order the vertices of the complete graph $K_m$ as $1, 2, \dots, m$. Two independent edges $ij$
and $st$ with $i < j$ and $s < t$ are *nested* if $i < s < t < j$ or $s < i < j < t$. A matching
is *non-nested* if no two of its edges are nested.

We write the edge with endpoints $i < j$ as the pair `(i, j)`.

*References:*
- J. Barát, *Non-nested matching*, Problem 1.1 in A. Onderko (ed.), *Open problems of the 33rd
  Workshop on Cycles and Colourings*,
  [arXiv:2511.02892v1](https://arxiv.org/abs/2511.02892v1) (2025).
- J. Barát, A. Gyárfás and G. Tóth, *Monochromatic spanning trees and matchings in ordered
  complete graphs*, J. Graph Theory 105 (4) (2024), 523–541.
  [arXiv:2210.10135v2](https://arxiv.org/abs/2210.10135v2)
- J. Barát, A. Freschi and G. Tóth, *Matchings avoiding ordered patterns*,
  [arXiv:2512.15461v2](https://arxiv.org/abs/2512.15461v2) (2025).
-/

@[expose] public section

namespace NonNestedMatching

variable {α : Type*} [LinearOrder α]

/-- Two edges `e` and `f`, each written with its smaller endpoint first, are *nested* if one of
them lies strictly inside the other. -/
def Nested (e f : α × α) : Prop :=
  (e.1 < f.1 ∧ f.2 < e.2) ∨ (f.1 < e.1 ∧ e.2 < f.2)

instance (e f : α × α) : Decidable (Nested e f) := by
  unfold Nested; infer_instance

/-- A finite set of pairs is a *matching* if each pair `(i, j)` satisfies `i < j` and distinct
pairs have no common endpoint. -/
def IsMatching (M : Finset (α × α)) : Prop :=
  (∀ e ∈ M, e.1 < e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

instance (M : Finset (α × α)) : Decidable (IsMatching M) := by
  unfold IsMatching; infer_instance

/-- A *non-nested matching* is a matching in which no two edges are nested. -/
def IsNonNestedMatching (M : Finset (α × α)) : Prop :=
  IsMatching M ∧ ∀ e ∈ M, ∀ f ∈ M, ¬ Nested e f

instance (M : Finset (α × α)) : Decidable (IsNonNestedMatching M) := by
  unfold IsNonNestedMatching; infer_instance

/-- Every red/blue colouring of the edges of the ordered complete graph on `Fin m` has a
monochromatic non-nested matching with `n` edges. The colour of the edge with endpoints `i < j`
is `c (i, j)`; the values of `c` at other pairs are not used. -/
def HasMonoNonNestedMatching (m n : ℕ) : Prop :=
  ∀ c : Fin m × Fin m → Bool, ∃ M : Finset (Fin m × Fin m),
    M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b

instance (m n : ℕ) : Decidable (HasMonoNonNestedMatching m n) := by
  unfold HasMonoNonNestedMatching; infer_instance

/-- Every red/blue colouring of the edges of the ordered complete graph on `Fin m` has either a
`false`-monochromatic non-nested matching with `k` edges or a `true`-monochromatic non-nested
matching with `n` edges (the two-colour off-diagonal Ramsey predicate for $R^*(k, n)$,
specializing [Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and
Tóth). -/
def HasNonNestedRamsey (m k n : ℕ) : Prop :=
  ∀ c : Fin m × Fin m → Bool,
    (∃ M : Finset (Fin m × Fin m),
      M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
    (∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true)

instance (m k n : ℕ) : Decidable (HasNonNestedRamsey m k n) := by
  unfold HasNonNestedRamsey; infer_instance

/-- Exact diagonal values $R_{\mathrm{nn}}(n) = 3n - 1$ for $1 \le n \le 5$
([Conjecture 2.5](https://arxiv.org/pdf/2210.10135v2#page=5) of Barát, Gyárfás and Tóth;
[Problem 1.1](https://arxiv.org/pdf/2511.02892v1#page=2) of Barát). -/
theorem ramsey_non_nested.variants.three_mul_sub_one_le_five (n : ℕ) (hn₁ : 1 ≤ n)
    (hn₅ : n ≤ 5) :
    IsLeast {m | HasMonoNonNestedMatching m n} (3 * n - 1) := by
  sorry

/-- Exact off-diagonal Ramsey number $R^*(4, n) = 2n + 3$ for every $n \ge 4$, resolving the
$k = 4$ two-colour infinite family of
[Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and Tóth. -/
theorem ramsey_non_nested_offdiag_four (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {m | HasNonNestedRamsey m 4 n} (2 * n + 3) := by
  sorry

/-- Exact off-diagonal Ramsey number $R^*(5, n) = 2n + 4$ for every $n \ge 5$, resolving the
$k = 5$ two-colour infinite family of
[Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and Tóth. -/
theorem ramsey_non_nested_offdiag_five (n : ℕ) (hn : 5 ≤ n) :
    IsLeast {m | HasNonNestedRamsey m 5 n} (2 * n + 4) := by
  sorry

/-- Unified off-diagonal Ramsey formula $R^*(k, n) = 2n + k - 1$ for all $1 \le k \le 5$ and
$k \le n$ (two-colour specialization of
[Conjecture 2.8](https://arxiv.org/pdf/2210.10135v2#page=6) of Barát, Gyárfás and Tóth). -/
theorem ramsey_non_nested_offdiag_le_five (k n : ℕ) (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5)
    (hkn : k ≤ n) :
    IsLeast {m | HasNonNestedRamsey m k n} (2 * n + k - 1) := by
  sorry

/-- Every $2$-coloured ordered complete graph on $4n - 6$ vertices ($n \ge 5$) contains a
monochromatic non-nested matching of size $n$, improving the published $4n - 3$ bound of Barát,
Gyárfás and Tóth ([Theorem 2.18](https://arxiv.org/pdf/2210.10135v2#page=7)) and independently
proving the $4n - 6$ bound reported in
[arXiv:2512.15461v2](https://arxiv.org/pdf/2512.15461v2#page=14) (Section 3.2). -/
theorem hasMonoNonNestedMatching_four_mul_sub_six (n : ℕ) (hn : 5 ≤ n) :
    HasMonoNonNestedMatching (4 * n - 6) n := by
  sorry

/-- For every $n \ge 1$, the ordered non-nested matching Ramsey number satisfies the lower bound
$3n - 1$ and the upper bound $\max(3n - 1, 4n - 6)$ (exact for $1 \le n \le 5$ and at most
$4n - 6$ for all $n \ge 5$). -/
theorem ramsey_non_nested_bounds (n : ℕ) (hn : 1 ≤ n) :
    3 * n - 1 ∈ lowerBounds {m | HasMonoNonNestedMatching m n} ∧
      HasMonoNonNestedMatching (max (3 * n - 1) (4 * n - 6)) n := by
  sorry

end NonNestedMatching
