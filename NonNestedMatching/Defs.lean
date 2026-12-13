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
# Shared definitions for `Solution`

Adapted and split from `FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean` at commit
`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322` (file commit
`a8dbfb69c8c69d5a7a776872f1b6d058790de5a6`): retains `Nested`, `IsMatching`,
`IsNonNestedMatching`, `HasMonoNonNestedMatching`, and their `Decidable` instances
token-for-token, replaces `FormalConjecturesUtil` with seven targeted `Mathlib.*` imports, and
adds `HasNonNestedRamsey` so `Solution` builds independently of `Challenge`'s `sorry` stubs.
-/

@[expose] public section

namespace Arxiv.«2511.02892»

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

end Arxiv.«2511.02892»
