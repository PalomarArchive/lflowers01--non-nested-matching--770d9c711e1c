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
# Kernel-safe reflective decision-tree verifier (`CertTree`)

Verifies finite ordered-matching Ramsey certificates on `Fin m` using pure structural recursion over
`CertTree m` and `List (Fin m × Fin m)` (`decide` in the Lean kernel, zero `native_decide`, zero
quotient operations inside the boolean checker).
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-- Binary decision tree over edge colours `c (u, v) : Bool` on `Fin m`. -/
inductive CertTree (m : ℕ) where
  | leaf (color : Bool) (edges : List (Fin m × Fin m))
  | branch (u v : Fin m) (onFalse onTrue : CertTree m)

/-- Strict endpoint monotonicity and cross-endpoint disjointness between two edges. -/
def OrderedDisjointPair {m : ℕ} (e f : Fin m × Fin m) : Prop :=
  e.1 < f.1 ∧ e.2 < f.2 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1

instance {m : ℕ} (e f : Fin m × Fin m) : Decidable (OrderedDisjointPair e f) := by
  unfold OrderedDisjointPair; infer_instance

/-- Computable pairwise check for `OrderedDisjointPair` along a list of edges. -/
def checkPairs {m : ℕ} : List (Fin m × Fin m) → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun f => decide (OrderedDisjointPair e f)) && checkPairs rest

/-- Computable check that `es` is a valid sorted non-nested `r`-matching contained in `fixed`. -/
def checkLeaf {m : ℕ} (r : ℕ) (es fixed : List (Fin m × Fin m)) : Bool :=
  decide (es.length = r) &&
    es.all (fun e => decide (e.1 < e.2)) &&
    checkPairs es &&
    es.all (fun e => decide (e ∈ fixed))

/-- Computable recursive verifier for `CertTree m` against target sizes `(k, n)` starting from
known `false`-edges `fixedF` and `true`-edges `fixedT`. -/
def verifyCertTree {m : ℕ} (k n : ℕ) :
    CertTree m → List (Fin m × Fin m) → List (Fin m × Fin m) → Bool
  | .leaf false es, fixedF, _ => checkLeaf k es fixedF
  | .leaf true es, _, fixedT => checkLeaf n es fixedT
  | .branch u v onF onT, fixedF, fixedT =>
    verifyCertTree k n onF ((u, v) :: fixedF) fixedT &&
      verifyCertTree k n onT fixedF ((u, v) :: fixedT)

theorem checkPairs_imp_pairwise {m : ℕ} {es : List (Fin m × Fin m)}
    (h : checkPairs es = true) : List.Pairwise OrderedDisjointPair es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun f hf => of_decide_eq_true (h.1 f hf), ih h.2⟩

private theorem pairwise_rel_or_symm {α : Type*} {R : α → α → Prop} {es : List α}
    (hp : List.Pairwise R es) {e f : α} (he : e ∈ es) (hf : f ∈ es) (hne : e ≠ f) :
    R e f ∨ R f e := by
  induction es with
  | nil => cases he
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp he with rfl | he' <;> rcases List.mem_cons.mp hf with rfl | hf'
    · exact absurd rfl hne
    · exact Or.inl (ha f hf')
    · exact Or.inr (ha e he')
    · exact ih hl he' hf'

private theorem nodup_of_pairwise_ordered {m : ℕ} {es : List (Fin m × Fin m)}
    (hp : List.Pairwise OrderedDisjointPair es) : es.Nodup := by
  induction es with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
    exact List.nodup_cons.mpr ⟨fun hmem => lt_irrefl a.1 (ha a hmem).1, ih hl⟩

/-- Soundness of `checkLeaf`: produces a monochromatic `Finset` non-nested matching of size `r`. -/
theorem checkLeaf_sound {m r : ℕ} {es fixed : List (Fin m × Fin m)}
    {c : Fin m × Fin m → Bool} {b : Bool}
    (h : checkLeaf r es fixed = true) (hFixed : ∀ e ∈ fixed, c e = b) :
    ∃ M : Finset (Fin m × Fin m),
      M.card = r ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = b := by
  simp only [checkLeaf, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen_dec, hup_dec⟩, hpairs⟩, hmem_dec⟩
  have hlen : es.length = r := of_decide_eq_true hlen_dec
  have hup : ∀ e ∈ es, e.1 < e.2 := fun e he => of_decide_eq_true (hup_dec e he)
  have hp : List.Pairwise OrderedDisjointPair es := checkPairs_imp_pairwise hpairs
  have hnodup : es.Nodup := nodup_of_pairwise_ordered hp
  refine ⟨es.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, hlen]
  · rw [isNonNestedMatching_iff_right_strictMono]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      exact hup e (List.mem_toFinset.mp he)
    · intro e he f hf hne
      rcases pairwise_rel_or_symm hp (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) hne with
          ⟨h1, h2, h12, h21⟩ | ⟨h1, h2, h12, h21⟩
      · exact ⟨ne_of_lt h1, h12, h21, ne_of_lt h2⟩
      · exact ⟨(ne_of_lt h1).symm, h21.symm, h12.symm, (ne_of_lt h2).symm⟩
    · intro e he f hf hef
      have hne : e ≠ f := fun h => ne_of_lt hef (congrArg Prod.fst h)
      rcases pairwise_rel_or_symm hp (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) hne with
          ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
      · exact h2
      · exact absurd h1 (lt_asymm hef)
  · intro e he
    exact hFixed e (of_decide_eq_true (hmem_dec e (List.mem_toFinset.mp he)))

/-- **Soundness of `verifyCertTree`**: if `verifyCertTree k n t fixedF fixedT = true`, then every
colouring `c` agreeing with `fixedF` (`false`) and `fixedT` (`true`) satisfies the `(k, n)`
off-diagonal Ramsey conclusion. -/
theorem verifyCertTree_sound {m k n : ℕ} {t : CertTree m}
    {fixedF fixedT : List (Fin m × Fin m)} {c : Fin m × Fin m → Bool}
    (hv : verifyCertTree k n t fixedF fixedT = true)
    (hF : ∀ e ∈ fixedF, c e = false) (hT : ∀ e ∈ fixedT, c e = true) :
    (∃ M : Finset (Fin m × Fin m),
      M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
    (∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true) := by
  induction t generalizing fixedF fixedT with
  | leaf col es =>
    cases col with
    | false =>
      simp only [verifyCertTree] at hv
      exact Or.inl (checkLeaf_sound hv hF)
    | true =>
      simp only [verifyCertTree] at hv
      exact Or.inr (checkLeaf_sound hv hT)
  | branch u v onF onT ihF ihT =>
    simp only [verifyCertTree, Bool.and_eq_true] at hv
    cases hc : c (u, v) with
    | false =>
      refine ihF hv.1 (fun e he => ?_) hT
      rcases List.mem_cons.mp he with rfl | he'
      · exact hc
      · exact hF e he'
    | true =>
      refine ihT hv.2 hF (fun e he => ?_)
      rcases List.mem_cons.mp he with rfl | he'
      · exact hc
      · exact hT e he'

end Arxiv.«2511.02892»
