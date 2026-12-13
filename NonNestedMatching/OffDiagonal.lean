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

public import NonNestedMatching.SmallCerts

/-!
# Infinite off-diagonal families ($1 \le k \le 5$), $R_{\mathrm{nn}}(5) = 14$, and $4n - 6$

Proves:
- `hasNonNestedRamsey_one` : `HasNonNestedRamsey (2 * n) 1 n` for all `n`
- `hasNonNestedRamsey_two` : `HasNonNestedRamsey (2 * n + 1) 2 n` for `2 ≤ n`
- `hasNonNestedRamsey_three` : `HasNonNestedRamsey (2 * n + 2) 3 n` for `3 ≤ n`
- `hasMonoNonNestedMatching_five` : `HasMonoNonNestedMatching 14 5`
- `hasNonNestedRamsey_four` : `HasNonNestedRamsey (2 * n + 3) 4 n` for `4 ≤ n`
- `hasNonNestedRamsey_five` : `HasNonNestedRamsey (2 * n + 4) 5 n` for `5 ≤ n`
- `hasMonoNonNestedMatching_four_mul_sub_six_aux` :
  `HasMonoNonNestedMatching (4 * n - 6) n` for `5 ≤ n`
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-- Empty `false`-matching witnesses `k = 0`. -/
theorem hasNonNestedRamsey_zero_left (m n : ℕ) : HasNonNestedRamsey m 0 n :=
  fun _ => Or.inl ⟨∅, rfl, isNonNestedMatching_empty, by simp⟩

/-- Empty `true`-matching witnesses `n = 0`. -/
theorem hasNonNestedRamsey_zero_right (m k : ℕ) : HasNonNestedRamsey m k 0 :=
  fun _ => Or.inr ⟨∅, rfl, isNonNestedMatching_empty, by simp⟩

/-- Transfer off-diagonal Ramsey conclusion from `revColoring c` back to `c`. -/
private theorem ramsey_of_revColoring {m k n : ℕ} {c : Fin m × Fin m → Bool}
    (h : (∃ M : Finset (Fin m × Fin m),
          M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, revColoring c e = false) ∨
         (∃ M : Finset (Fin m × Fin m),
          M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, revColoring c e = true)) :
    (∃ M : Finset (Fin m × Fin m),
      M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
    (∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true) := by
  rcases h with ⟨M, hcM, hNN, hb⟩ | ⟨M, hcM, hNN, hb⟩
  · obtain ⟨hc', hNN'⟩ := hNN.image_revEdge
    refine Or.inl ⟨M.image revEdge, hc'.trans hcM, hNN', fun e he => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hb p hp
  · obtain ⟨hc', hNN'⟩ := hNN.image_revEdge
    refine Or.inr ⟨M.image revEdge, hc'.trans hcM, hNN', fun e he => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hb p hp

/-- Disjoint threshold union: if all right endpoints of `M₁` lie below `t` and all left endpoints
of `M₂` lie at or above `t`, their union is a non-nested matching of size `M₁.card + M₂.card`. -/
theorem IsNonNestedMatching.union_split {m : ℕ} (t : ℕ)
    {M₁ M₂ : Finset (Fin m × Fin m)}
    (hNN₁ : IsNonNestedMatching M₁) (hNN₂ : IsNonNestedMatching M₂)
    (h₁ : ∀ e ∈ M₁, e.2.1 < t) (h₂ : ∀ f ∈ M₂, t ≤ f.1.1) :
    (M₁ ∪ M₂).card = M₁.card + M₂.card ∧ IsNonNestedMatching (M₁ ∪ M₂) := by
  refine hNN₁.union_of_safe (S := contigPrefix m t) hNN₂ (fun e he => ?_) (fun f hf => ?_)
  · have hlt : e.1.1 < e.2.1 := hNN₁.1.1 e he
    have he2 := h₁ e he
    exact isSafeEdge_contigPrefix (by omega) he2
  · have hlt : f.1.1 < f.2.1 := hNN₂.1.1 f hf
    have hf1 := h₂ f hf
    rw [mem_contigPrefix, mem_contigPrefix]
    omega

/-! ## Row `k = 1`: `R*(1, n) = 2n` -/

theorem hasNonNestedRamsey_one : ∀ n : ℕ, HasNonNestedRamsey (2 * n) 1 n
  | 0 => hasNonNestedRamsey_zero_right 0 1
  | n + 1 => by
    intro c
    let m : ℕ := 2 * (n + 1)
    let e₀ : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have he₀_lt : e₀.1 < e₀.2 := Fin.lt_def.mpr (by simp [e₀])
    cases hc₀ : c e₀ with
    | false =>
      exact Or.inl ⟨{e₀}, Finset.card_singleton e₀, isNonNestedMatching_singleton he₀_lt,
        fun e he => (Finset.mem_singleton.mp he) ▸ hc₀⟩
    | true =>
      have hc2 : ((contigPrefix m 2)ᶜ).card = 2 * n := by
        rw [card_compl_contigPrefix (by omega)]
        omega
      have hs₀ : IsSafeEdge (contigPrefix m 2) e₀ :=
        isSafeEdge_contigPrefix (by simp [e₀]) (by simp [e₀])
      exact safe_subset_reduction (k := 1) (n := n + 1) (a := 0) (b := 1)
        (contigPrefix m 2) hc2 (Nat.zero_le 1) (by omega)
        (hasNonNestedRamsey_one n)
        ⟨∅, rfl, isNonNestedMatching_empty, by simp, by simp⟩
        ⟨{e₀}, Finset.card_singleton e₀, isNonNestedMatching_singleton he₀_lt,
          fun e he => (Finset.mem_singleton.mp he) ▸ hs₀,
          fun e he => (Finset.mem_singleton.mp he) ▸ hc₀⟩

/-! ## General `K_4` safe-prefix reduction lemma -/

/-- On `Fin m` (`4 ≤ m`), either a `true` edge inside `{0, 1, 2, 3}` triggers a safe reduction with
`(a, b) ∈ {(0, 1), (1, 1), (2, 1)}` (`s = a + 2 * b`), or all six edges of `{0, 1, 2, 3}` are
`false`. -/
theorem k4_has_true_reduces {m k n : ℕ} (hm : 4 ≤ m) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (h01 : HasNonNestedRamsey (m - 2) k (n - 1))
    (h11 : HasNonNestedRamsey (m - 3) (k - 1) (n - 1))
    (h21 : HasNonNestedRamsey (m - 4) (k - 2) (n - 1))
    (c : Fin m × Fin m → Bool) :
    ((∃ M : Finset (Fin m × Fin m),
        M.card = k ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
     (∃ M : Finset (Fin m × Fin m),
        M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true)) ∨
    (c (⟨0, by omega⟩, ⟨1, by omega⟩) = false ∧
     c (⟨0, by omega⟩, ⟨2, by omega⟩) = false ∧
     c (⟨1, by omega⟩, ⟨2, by omega⟩) = false ∧
     c (⟨0, by omega⟩, ⟨3, by omega⟩) = false ∧
     c (⟨1, by omega⟩, ⟨3, by omega⟩) = false ∧
     c (⟨2, by omega⟩, ⟨3, by omega⟩) = false) := by
  let e01 : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let e02 : Fin m × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let e12 : Fin m × Fin m := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let e03 : Fin m × Fin m := (⟨0, by omega⟩, ⟨3, by omega⟩)
  let e13 : Fin m × Fin m := (⟨1, by omega⟩, ⟨3, by omega⟩)
  let e23 : Fin m × Fin m := (⟨2, by omega⟩, ⟨3, by omega⟩)
  cases hc01 : c e01 with
  | true =>
    refine Or.inl (safe_subset_reduction (k := k) (n := n) (a := 0) (b := 1)
      (contigPrefix m 2) (card_compl_contigPrefix (by omega)) (Nat.zero_le k) hn h01
      ⟨∅, rfl, isNonNestedMatching_empty, by simp, by simp⟩
      ⟨{e01}, Finset.card_singleton e01,
        isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e01])),
        fun e he => (Finset.mem_singleton.mp he) ▸
          isSafeEdge_contigPrefix (by simp [e01]) (by simp [e01]),
        fun e he => (Finset.mem_singleton.mp he) ▸ hc01⟩)
  | false =>
    cases hc02 : c e02 with
    | true =>
      refine Or.inl (safe_subset_reduction (k := k) (n := n) (a := 1) (b := 1)
        (contigPrefix m 3) (card_compl_contigPrefix (by omega)) (by omega) hn h11
        ⟨{e01}, Finset.card_singleton e01,
          isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e01])),
          fun e he => (Finset.mem_singleton.mp he) ▸
            isSafeEdge_contigPrefix (by simp [e01]) (by simp [e01]),
          fun e he => (Finset.mem_singleton.mp he) ▸ hc01⟩
        ⟨{e02}, Finset.card_singleton e02,
          isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e02])),
          fun e he => (Finset.mem_singleton.mp he) ▸
            isSafeEdge_contigPrefix (by simp [e02]) (by simp [e02]),
          fun e he => (Finset.mem_singleton.mp he) ▸ hc02⟩)
    | false =>
      cases hc12 : c e12 with
      | true =>
        refine Or.inl (safe_subset_reduction (k := k) (n := n) (a := 1) (b := 1)
          (contigPrefix m 3) (card_compl_contigPrefix (by omega)) (by omega) hn h11
          ⟨{e01}, Finset.card_singleton e01,
            isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e01])),
            fun e he => (Finset.mem_singleton.mp he) ▸
              isSafeEdge_contigPrefix (by simp [e01]) (by simp [e01]),
            fun e he => (Finset.mem_singleton.mp he) ▸ hc01⟩
          ⟨{e12}, Finset.card_singleton e12,
            isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e12])),
            fun e he => (Finset.mem_singleton.mp he) ▸
              isSafeEdge_contigPrefix (by simp [e12]) (by simp [e12]),
            fun e he => (Finset.mem_singleton.mp he) ▸ hc12⟩)
      | false =>
        have hs01_h : IsSafeEdge (singleHolePrefix m 3 2) e01 :=
          isSafeEdge_singleHolePrefix (by omega) (by simp [e01]) (by simp [e01]) (by simp [e01])
        cases hc03 : c e03 with
        | true =>
          have hs03_h : IsSafeEdge (singleHolePrefix m 3 2) e03 :=
            isSafeEdge_singleHolePrefix (by omega) (by simp [e03]) (by simp [e03]) (by simp [e03])
          refine Or.inl (safe_subset_reduction (k := k) (n := n) (a := 1) (b := 1)
            (singleHolePrefix m 3 2)
            (card_compl_singleHolePrefix (by omega) (by omega)) (by omega) hn h11
            ⟨{e01}, Finset.card_singleton e01,
              isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e01])),
              fun e he => (Finset.mem_singleton.mp he) ▸ hs01_h,
              fun e he => (Finset.mem_singleton.mp he) ▸ hc01⟩
            ⟨{e03}, Finset.card_singleton e03,
              isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e03])),
              fun e he => (Finset.mem_singleton.mp he) ▸ hs03_h,
              fun e he => (Finset.mem_singleton.mp he) ▸ hc03⟩)
        | false =>
          cases hc13 : c e13 with
          | true =>
            have hs13_h : IsSafeEdge (singleHolePrefix m 3 2) e13 :=
              isSafeEdge_singleHolePrefix (by omega) (by simp [e13]) (by simp [e13]) (by simp [e13])
            refine Or.inl (safe_subset_reduction (k := k) (n := n) (a := 1) (b := 1)
              (singleHolePrefix m 3 2)
              (card_compl_singleHolePrefix (by omega) (by omega)) (by omega) hn h11
              ⟨{e01}, Finset.card_singleton e01,
                isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e01])),
                fun e he => (Finset.mem_singleton.mp he) ▸ hs01_h,
                fun e he => (Finset.mem_singleton.mp he) ▸ hc01⟩
              ⟨{e13}, Finset.card_singleton e13,
                isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e13])),
                fun e he => (Finset.mem_singleton.mp he) ▸ hs13_h,
                fun e he => (Finset.mem_singleton.mp he) ▸ hc13⟩)
          | false =>
            cases hc23 : c e23 with
            | true =>
              obtain ⟨hcPair, hNNPair⟩ := pair_isNonNestedMatching (e := e02) (f := e13)
                (Fin.lt_def.mpr (by simp [e02])) (Fin.lt_def.mpr (by simp [e13]))
                (Fin.lt_def.mpr (by simp [e02, e13])) (Fin.lt_def.mpr (by simp [e02, e13]))
                (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
                (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
              have hsPair : ∀ e ∈ ({e02, e13} : Finset (Fin m × Fin m)),
                  IsSafeEdge (contigPrefix m 4) e := by
                intro e he
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact isSafeEdge_contigPrefix (by simp [e02]) (by simp [e02])
                · rw [Finset.mem_singleton.mp he']
                  exact isSafeEdge_contigPrefix (by simp [e13]) (by simp [e13])
              have hcolPair : ∀ e ∈ ({e02, e13} : Finset (Fin m × Fin m)), c e = false := by
                intro e he
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact hc02
                · rw [Finset.mem_singleton.mp he']; exact hc13
              refine Or.inl (safe_subset_reduction (k := k) (n := n) (a := 2) (b := 1)
                (contigPrefix m 4)
                (card_compl_contigPrefix (by omega)) hk hn h21
                ⟨{e02, e13}, hcPair, hNNPair, hsPair, hcolPair⟩
                ⟨{e23}, Finset.card_singleton e23,
                  isNonNestedMatching_singleton (Fin.lt_def.mpr (by simp [e23])),
                  fun e he => (Finset.mem_singleton.mp he) ▸
                    isSafeEdge_contigPrefix (by simp [e23]) (by simp [e23]),
                  fun e he => (Finset.mem_singleton.mp he) ▸ hc23⟩)
            | false =>
              exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Rows `k = 2, 3, 4` and `HasMonoNonNestedMatching 14 5` -/

theorem hasNonNestedRamsey_two (n : ℕ) (hn : 2 ≤ n) : HasNonNestedRamsey (2 * n + 1) 2 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact (hasMonoNonNestedMatching_iff_diag 5 2).mp hasMonoNonNestedMatching_two
  | succ d ih =>
    intro c
    let m : ℕ := 2 * (2 + (d + 1)) + 1
    have h01 : HasNonNestedRamsey (m - 2) 2 (2 + d) := by
      have heq : m - 2 = 2 * (2 + d) + 1 := by omega
      rw [heq]; exact ih (by omega)
    have h11 : HasNonNestedRamsey (m - 3) 1 (2 + d) := by
      have heq : m - 3 = 2 * (2 + d) := by omega
      rw [heq]; exact hasNonNestedRamsey_one (2 + d)
    have h21 : HasNonNestedRamsey (m - 4) 0 (2 + d) := hasNonNestedRamsey_zero_left _ _
    rcases k4_has_true_reduces (m := m) (k := 2) (n := 2 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 c with hDone | ⟨_, hc02, _, _, hc13, _⟩
    · exact hDone
    · let e02 : Fin m × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
      let e13 : Fin m × Fin m := (⟨1, by omega⟩, ⟨3, by omega⟩)
      obtain ⟨hcP, hNNP⟩ := pair_isNonNestedMatching (e := e02) (f := e13)
        (Fin.lt_def.mpr (by simp [e02])) (Fin.lt_def.mpr (by simp [e13]))
        (Fin.lt_def.mpr (by simp [e02, e13])) (Fin.lt_def.mpr (by simp [e02, e13]))
        (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
        (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
      refine Or.inl ⟨{e02, e13}, hcP, hNNP, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hc02
      · rw [Finset.mem_singleton.mp he']; exact hc13

private theorem rightSingle_false {m : ℕ} (hm : 4 ≤ m) {c : Fin m × Fin m → Bool}
    (hrc01 : revColoring c (⟨0, by omega⟩, ⟨1, by omega⟩) = false) :
    ∃ MR : Finset (Fin m × Fin m),
      MR.card = 1 ∧ IsNonNestedMatching MR ∧
        (∀ f ∈ MR, m - 2 ≤ f.1.1) ∧ ∀ f ∈ MR, c f = false := by
  let f₀ : Fin m × Fin m := revEdge (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hf₀_lt : f₀.1 < f₀.2 := Fin.lt_def.mpr (by dsimp [f₀, revEdge, revFin]; omega)
  refine ⟨{f₀}, Finset.card_singleton f₀, isNonNestedMatching_singleton hf₀_lt, ?_, ?_⟩
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    dsimp [f₀, revEdge, revFin]
    omega
  · intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact hrc01

theorem hasNonNestedRamsey_three (n : ℕ) (hn : 3 ≤ n) : HasNonNestedRamsey (2 * n + 2) 3 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact (hasMonoNonNestedMatching_iff_diag 8 3).mp hasMonoNonNestedMatching_three
  | succ d ih =>
    intro c
    let m : ℕ := 2 * (3 + (d + 1)) + 2
    have h01 : HasNonNestedRamsey (m - 2) 3 (3 + d) := by
      have heq : m - 2 = 2 * (3 + d) + 2 := by omega
      rw [heq]; exact ih (by omega)
    have h11 : HasNonNestedRamsey (m - 3) 2 (3 + d) := by
      have heq : m - 3 = 2 * (3 + d) + 1 := by omega
      rw [heq]; exact hasNonNestedRamsey_two (3 + d) (by omega)
    have h21 : HasNonNestedRamsey (m - 4) 1 (3 + d) := by
      have heq : m - 4 = 2 * (3 + d) := by omega
      rw [heq]; exact hasNonNestedRamsey_one (3 + d)
    rcases k4_has_true_reduces (m := m) (k := 3) (n := 3 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 c with hDone | ⟨_, hc02, _, _, hc13, _⟩
    · exact hDone
    rcases k4_has_true_reduces (m := m) (k := 3) (n := 3 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 (revColoring c) with hDoneR | ⟨hrc01, _, _, _, _, _⟩
    · exact ramsey_of_revColoring hDoneR
    · let e02 : Fin m × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
      let e13 : Fin m × Fin m := (⟨1, by omega⟩, ⟨3, by omega⟩)
      obtain ⟨hcL, hNNL⟩ := pair_isNonNestedMatching (e := e02) (f := e13)
        (Fin.lt_def.mpr (by simp [e02])) (Fin.lt_def.mpr (by simp [e13]))
        (Fin.lt_def.mpr (by simp [e02, e13])) (Fin.lt_def.mpr (by simp [e02, e13]))
        (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
        (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
      obtain ⟨MR, hcR, hNNR, hgeR, hcolR⟩ := rightSingle_false (m := m) (by omega) hrc01
      obtain ⟨hcU, hNNU⟩ := hNNL.union_split 4 hNNR
        (fun e he => by
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp [e02]
          · rw [Finset.mem_singleton.mp he']; simp [e13])
        (fun f hf => by have := hgeR f hf; omega)
      refine Or.inl ⟨{e02, e13} ∪ MR, ?_, hNNU, ?_⟩
      · rw [hcU, hcL, hcR]
      · intro e he
        rcases Finset.mem_union.mp he with heL | heR
        · rcases Finset.mem_insert.mp heL with rfl | he'
          · exact hc02
          · rw [Finset.mem_singleton.mp he']; exact hc13
        · exact hcolR e heR

/-- Exact diagonal upper bound `R_{\mathrm{nn}}(5) \le 14`. -/
theorem hasMonoNonNestedMatching_five : HasMonoNonNestedMatching 14 5 :=
  hasMonoNonNestedMatching_five_of_offdiag34 (hasNonNestedRamsey_three 4 (by decide))

/-- Right-suffix 2-matching `{revEdge (1, 3), revEdge (0, 2)}` on `Fin m` (`4 ≤ m`). -/
private theorem rightPair_false {m : ℕ} (hm : 4 ≤ m) {c : Fin m × Fin m → Bool}
    (hrc02 : revColoring c (⟨0, by omega⟩, ⟨2, by omega⟩) = false)
    (hrc13 : revColoring c (⟨1, by omega⟩, ⟨3, by omega⟩) = false) :
    ∃ MR : Finset (Fin m × Fin m),
      MR.card = 2 ∧ IsNonNestedMatching MR ∧
        (∀ f ∈ MR, m - 4 ≤ f.1.1) ∧ ∀ f ∈ MR, c f = false := by
  let f₁ : Fin m × Fin m := revEdge (⟨1, by omega⟩, ⟨3, by omega⟩)
  let f₂ : Fin m × Fin m := revEdge (⟨0, by omega⟩, ⟨2, by omega⟩)
  obtain ⟨hcR, hNNR⟩ := pair_isNonNestedMatching (e := f₁) (f := f₂)
    (Fin.lt_def.mpr (by dsimp [f₁, revEdge, revFin]; omega))
    (Fin.lt_def.mpr (by dsimp [f₂, revEdge, revFin]; omega))
    (Fin.lt_def.mpr (by dsimp [f₁, f₂, revEdge, revFin]; omega))
    (Fin.lt_def.mpr (by dsimp [f₁, f₂, revEdge, revFin]; omega))
    (fun h => by have := congrArg Fin.val h; dsimp [f₁, f₂, revEdge, revFin] at this; omega)
    (fun h => by have := congrArg Fin.val h; dsimp [f₁, f₂, revEdge, revFin] at this; omega)
  refine ⟨{f₁, f₂}, hcR, hNNR, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · dsimp [f₁, revEdge, revFin]; omega
    · rw [Finset.mem_singleton.mp hf']; dsimp [f₂, revEdge, revFin]; omega
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact hrc13
    · rw [Finset.mem_singleton.mp hf']; exact hrc02

theorem hasNonNestedRamsey_four (n : ℕ) (hn : 4 ≤ n) : HasNonNestedRamsey (2 * n + 3) 4 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact (hasMonoNonNestedMatching_iff_diag 11 4).mp hasMonoNonNestedMatching_four
  | succ d ih =>
    intro c
    let m : ℕ := 2 * (4 + (d + 1)) + 3
    have h01 : HasNonNestedRamsey (m - 2) 4 (4 + d) := by
      have heq : m - 2 = 2 * (4 + d) + 3 := by omega
      rw [heq]; exact ih (by omega)
    have h11 : HasNonNestedRamsey (m - 3) 3 (4 + d) := by
      have heq : m - 3 = 2 * (4 + d) + 2 := by omega
      rw [heq]; exact hasNonNestedRamsey_three (4 + d) (by omega)
    have h21 : HasNonNestedRamsey (m - 4) 2 (4 + d) := by
      have heq : m - 4 = 2 * (4 + d) + 1 := by omega
      rw [heq]; exact hasNonNestedRamsey_two (4 + d) (by omega)
    rcases k4_has_true_reduces (m := m) (k := 4) (n := 4 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 c with hDone | ⟨_, hc02, _, _, hc13, _⟩
    · exact hDone
    rcases k4_has_true_reduces (m := m) (k := 4) (n := 4 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 (revColoring c) with hDoneR | ⟨_, hrc02, _, _, hrc13, _⟩
    · exact ramsey_of_revColoring hDoneR
    · let e02 : Fin m × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
      let e13 : Fin m × Fin m := (⟨1, by omega⟩, ⟨3, by omega⟩)
      obtain ⟨hcL, hNNL⟩ := pair_isNonNestedMatching (e := e02) (f := e13)
        (Fin.lt_def.mpr (by simp [e02])) (Fin.lt_def.mpr (by simp [e13]))
        (Fin.lt_def.mpr (by simp [e02, e13])) (Fin.lt_def.mpr (by simp [e02, e13]))
        (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
        (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
      obtain ⟨MR, hcR, hNNR, hgeR, hcolR⟩ := rightPair_false (m := m) (by omega) hrc02 hrc13
      obtain ⟨hcU, hNNU⟩ := hNNL.union_split 4 hNNR
        (fun e he => by
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp [e02]
          · rw [Finset.mem_singleton.mp he']; simp [e13])
        (fun f hf => by have := hgeR f hf; omega)
      refine Or.inl ⟨{e02, e13} ∪ MR, ?_, hNNU, ?_⟩
      · rw [hcU, hcL, hcR]
      · intro e he
        rcases Finset.mem_union.mp he with heL | heR
        · rcases Finset.mem_insert.mp heL with rfl | he'
          · exact hc02
          · rw [Finset.mem_singleton.mp he']; exact hc13
        · exact hcolR e heR

/-! ## Row `k = 5`: `R*(5, n) = 2n + 4` and diagonal `4n - 6` -/

private theorem five_false_of_w7 {m : ℕ} (hm : 11 ≤ m) {c : Fin m × Fin m → Bool}
    {MR : Finset (Fin m × Fin m)} (hcR : MR.card = 2) (hNNR : IsNonNestedMatching MR)
    (hgeR : ∀ f ∈ MR, m - 4 ≤ f.1.1) (hcolR : ∀ f ∈ MR, c f = false)
    (w : List (Fin 7 × Fin 7)) (hw : checkLeaf 3 w w = true)
    (hw_col : ∀ p ∈ w, c (Fin.castLE (by omega) p.1, Fin.castLE (by omega) p.2) = false) :
    ∃ M : Finset (Fin m × Fin m),
      M.card = 5 ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false := by
  let emb : Fin 7 → Fin m := Fin.castLE (by omega)
  have hemb : StrictMono emb := fun _ _ hij => hij
  obtain ⟨M₀, hc₀, hNN₀, hb₀⟩ := checkLeaf_sound (r := 3) (es := w) (fixed := w)
    (c := fun p => c (emb p.1, emb p.2)) (b := false) hw hw_col
  obtain ⟨hc', hNN'⟩ := hNN₀.image_strictMono hemb
  let M₃ := M₀.image (fun p => (emb p.1, emb p.2))
  obtain ⟨hcU, hNNU⟩ := hNN'.union_split 7 hNNR
    (fun e he => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he; exact p.2.2)
    (fun f hf => by have := hgeR f hf; omega)
  refine ⟨M₃ ∪ MR, ?_, hNNU, ?_⟩
  · rw [hcU, hc', hc₀, hcR]
  · intro e he
    rcases Finset.mem_union.mp he with heL | heR
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp heL
      exact hb₀ p hp
    · exact hcolR e heR

theorem hasNonNestedRamsey_five (n : ℕ) (hn : 5 ≤ n) : HasNonNestedRamsey (2 * n + 4) 5 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact (hasMonoNonNestedMatching_iff_diag 14 5).mp hasMonoNonNestedMatching_five
  | succ d ih =>
    intro c
    let m : ℕ := 2 * (5 + (d + 1)) + 4
    have h01 : HasNonNestedRamsey (m - 2) 5 (5 + d) := by
      have heq : m - 2 = 2 * (5 + d) + 4 := by omega
      rw [heq]; exact ih (by omega)
    have h11 : HasNonNestedRamsey (m - 3) 4 (5 + d) := by
      have heq : m - 3 = 2 * (5 + d) + 3 := by omega
      rw [heq]; exact hasNonNestedRamsey_four (5 + d) (by omega)
    have h21 : HasNonNestedRamsey (m - 4) 3 (5 + d) := by
      have heq : m - 4 = 2 * (5 + d) + 2 := by omega
      rw [heq]; exact hasNonNestedRamsey_three (5 + d) (by omega)
    rcases k4_has_true_reduces (m := m) (k := 5) (n := 5 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 c with hDone | ⟨hc01, hc02, _, hc03, hc13, _⟩
    · exact hDone
    rcases k4_has_true_reduces (m := m) (k := 5) (n := 5 + (d + 1)) (by omega) (by decide)
        (by omega) h01 h11 h21 (revColoring c) with hDoneR | ⟨_, hrc02, _, _, hrc13, _⟩
    · exact ramsey_of_revColoring hDoneR
    obtain ⟨MR, hcR, hNNR, hgeR, hcolR⟩ := rightPair_false (m := m) (by omega) hrc02 hrc13
    have hRem6 : HasNonNestedRamsey (m - 6) (5 - 2) (5 + (d + 1) - 2) := by
      have heq1 : m - 6 = 2 * (4 + d) + 2 := by omega
      have heq2 : 5 + (d + 1) - 2 = 4 + d := by omega
      rw [heq1, heq2]
      exact hasNonNestedRamsey_three (4 + d) (by omega)
    let e02 : Fin m × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
    let e13 : Fin m × Fin m := (⟨1, by omega⟩, ⟨3, by omega⟩)
    let e14 : Fin m × Fin m := (⟨1, by omega⟩, ⟨4, by omega⟩)
    let e24 : Fin m × Fin m := (⟨2, by omega⟩, ⟨4, by omega⟩)
    let e25 : Fin m × Fin m := (⟨2, by omega⟩, ⟨5, by omega⟩)
    let e35 : Fin m × Fin m := (⟨3, by omega⟩, ⟨5, by omega⟩)
    let e36 : Fin m × Fin m := (⟨3, by omega⟩, ⟨6, by omega⟩)
    obtain ⟨hcF2, hNNF2⟩ := pair_isNonNestedMatching (e := e02) (f := e13)
      (Fin.lt_def.mpr (by simp [e02])) (Fin.lt_def.mpr (by simp [e13]))
      (Fin.lt_def.mpr (by simp [e02, e13])) (Fin.lt_def.mpr (by simp [e02, e13]))
      (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
      (fun h => by have := congrArg Fin.val h; simp [e02, e13] at this)
    have hcolF2 : ∀ e ∈ ({e02, e13} : Finset (Fin m × Fin m)), c e = false := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hc02
      · rw [Finset.mem_singleton.mp he']; exact hc13
    cases hc24 : c e24 with
    | true =>
      cases hc36 : c e36 with
      | true =>
        -- S = singleHolePrefix m 6 5 = {0, 1, 2, 3, 4, 6}, M_B = {(2, 4), (3, 6)}
        obtain ⟨hcB, hNNB⟩ := pair_isNonNestedMatching (e := e24) (f := e36)
          (Fin.lt_def.mpr (by simp [e24])) (Fin.lt_def.mpr (by simp [e36]))
          (Fin.lt_def.mpr (by simp [e24, e36])) (Fin.lt_def.mpr (by simp [e24, e36]))
          (fun h => by have := congrArg Fin.val h; simp [e24, e36] at this)
          (fun h => by have := congrArg Fin.val h; simp [e24, e36] at this)
        exact safe_subset_reduction (k := 5) (n := 5 + (d + 1)) (a := 2) (b := 2)
          (singleHolePrefix m 6 5)
          (card_compl_singleHolePrefix (by omega) (by omega)) (by decide) (by omega)
          hRem6
          ⟨{e02, e13}, hcF2, hNNF2, fun e he => by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact isSafeEdge_singleHolePrefix (by omega) (by simp [e02]) (by simp [e02])
                (by simp [e02])
            · rw [Finset.mem_singleton.mp he']
              exact isSafeEdge_singleHolePrefix (by omega) (by simp [e13]) (by simp [e13])
                (by simp [e13]), hcolF2⟩
          ⟨{e24, e36}, hcB, hNNB, fun e he => by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact isSafeEdge_singleHolePrefix (by omega) (by simp [e24]) (by simp [e24])
                (by simp [e24])
            · rw [Finset.mem_singleton.mp he']
              exact isSafeEdge_singleHolePrefix (by omega) (by simp [e36]) (by simp [e36])
                (by simp [e36]),
            fun e he => by
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact hc24
              · rw [Finset.mem_singleton.mp he']; exact hc36⟩
      | false =>
        cases hc25 : c e25 with
        | false =>
          exact Or.inl (five_false_of_w7 (m := m) (by omega) hcR hNNR hgeR hcolR
            [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩),
             (⟨3, by decide⟩, ⟨6, by decide⟩)] (by decide) (by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact hc01
              · exact hc25
              · exact hc36))
        | true =>
          cases hc14 : c e14 with
          | false =>
            exact Or.inl (five_false_of_w7 (m := m) (by omega) hcR hNNR hgeR hcolR
              [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩),
               (⟨3, by decide⟩, ⟨6, by decide⟩)] (by decide) (by
                intro p hp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl
                · exact hc02
                · exact hc14
                · exact hc36))
          | true =>
            -- S = contigPrefix m 6 = {0..5}, M_B = {(1, 4), (2, 5)}
            obtain ⟨hcB, hNNB⟩ := pair_isNonNestedMatching (e := e14) (f := e25)
              (Fin.lt_def.mpr (by simp [e14])) (Fin.lt_def.mpr (by simp [e25]))
              (Fin.lt_def.mpr (by simp [e14, e25])) (Fin.lt_def.mpr (by simp [e14, e25]))
              (fun h => by have := congrArg Fin.val h; simp [e14, e25] at this)
              (fun h => by have := congrArg Fin.val h; simp [e14, e25] at this)
            exact safe_subset_reduction (k := 5) (n := 5 + (d + 1)) (a := 2) (b := 2)
              (contigPrefix m 6)
              (card_compl_contigPrefix (by omega)) (by decide) (by omega)
              hRem6
              ⟨{e02, e13}, hcF2, hNNF2, fun e he => by
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact isSafeEdge_contigPrefix (by simp [e02]) (by simp [e02])
                · rw [Finset.mem_singleton.mp he']
                  exact isSafeEdge_contigPrefix (by simp [e13]) (by simp [e13]), hcolF2⟩
              ⟨{e14, e25}, hcB, hNNB, fun e he => by
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact isSafeEdge_contigPrefix (by simp [e14]) (by simp [e14])
                · rw [Finset.mem_singleton.mp he']
                  exact isSafeEdge_contigPrefix (by simp [e25]) (by simp [e25]),
                fun e he => by
                  rcases Finset.mem_insert.mp he with rfl | he'
                  · exact hc14
                  · rw [Finset.mem_singleton.mp he']; exact hc25⟩
    | false =>
      cases hc35 : c e35 with
      | false =>
        exact Or.inl (five_false_of_w7 (m := m) (by omega) hcR hNNR hgeR hcolR
          [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩),
           (⟨3, by decide⟩, ⟨5, by decide⟩)] (by decide) (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact hc01
            · exact hc24
            · exact hc35))
      | true =>
        cases hc36 : c e36 with
        | false =>
          exact Or.inl (five_false_of_w7 (m := m) (by omega) hcR hNNR hgeR hcolR
            [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩),
             (⟨3, by decide⟩, ⟨6, by decide⟩)] (by decide) (by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact hc01
              · exact hc24
              · exact hc36))
        | true =>
          cases hc25 : c e25 with
          | true =>
            -- S = singleHolePrefix m 6 4 = {0, 1, 2, 3, 5, 6}, M_B = {(2, 5), (3, 6)}
            obtain ⟨hcB, hNNB⟩ := pair_isNonNestedMatching (e := e25) (f := e36)
              (Fin.lt_def.mpr (by simp [e25])) (Fin.lt_def.mpr (by simp [e36]))
              (Fin.lt_def.mpr (by simp [e25, e36])) (Fin.lt_def.mpr (by simp [e25, e36]))
              (fun h => by have := congrArg Fin.val h; simp [e25, e36] at this)
              (fun h => by have := congrArg Fin.val h; simp [e25, e36] at this)
            exact safe_subset_reduction (k := 5) (n := 5 + (d + 1)) (a := 2) (b := 2)
              (singleHolePrefix m 6 4)
              (card_compl_singleHolePrefix (by omega) (by omega)) (by decide) (by omega)
              hRem6
              ⟨{e02, e13}, hcF2, hNNF2, fun e he => by
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact isSafeEdge_singleHolePrefix (by omega) (by simp [e02]) (by simp [e02])
                    (by simp [e02])
                · rw [Finset.mem_singleton.mp he']
                  exact isSafeEdge_singleHolePrefix (by omega) (by simp [e13]) (by simp [e13])
                    (by simp [e13]), hcolF2⟩
              ⟨{e25, e36}, hcB, hNNB, fun e he => by
                rcases Finset.mem_insert.mp he with rfl | he'
                · exact isSafeEdge_singleHolePrefix (by omega) (by simp [e25]) (by simp [e25])
                    (by simp [e25])
                · rw [Finset.mem_singleton.mp he']
                  exact isSafeEdge_singleHolePrefix (by omega) (by simp [e36]) (by simp [e36])
                    (by simp [e36]),
                fun e he => by
                  rcases Finset.mem_insert.mp he with rfl | he'
                  · exact hc25
                  · rw [Finset.mem_singleton.mp he']; exact hc36⟩
          | false =>
            cases hc14 : c e14 with
            | true =>
              -- S = contigPrefix m 6 = {0..5}, M_B = {(1, 4), (3, 5)}
              obtain ⟨hcB, hNNB⟩ := pair_isNonNestedMatching (e := e14) (f := e35)
                (Fin.lt_def.mpr (by simp [e14])) (Fin.lt_def.mpr (by simp [e35]))
                (Fin.lt_def.mpr (by simp [e14, e35])) (Fin.lt_def.mpr (by simp [e14, e35]))
                (fun h => by have := congrArg Fin.val h; simp [e14, e35] at this)
                (fun h => by have := congrArg Fin.val h; simp [e14, e35] at this)
              exact safe_subset_reduction (k := 5) (n := 5 + (d + 1)) (a := 2) (b := 2)
                (contigPrefix m 6)
                (card_compl_contigPrefix (by omega)) (by decide) (by omega)
                hRem6
                ⟨{e02, e13}, hcF2, hNNF2, fun e he => by
                  rcases Finset.mem_insert.mp he with rfl | he'
                  · exact isSafeEdge_contigPrefix (by simp [e02]) (by simp [e02])
                  · rw [Finset.mem_singleton.mp he']
                    exact isSafeEdge_contigPrefix (by simp [e13]) (by simp [e13]), hcolF2⟩
                ⟨{e14, e35}, hcB, hNNB, fun e he => by
                  rcases Finset.mem_insert.mp he with rfl | he'
                  · exact isSafeEdge_contigPrefix (by simp [e14]) (by simp [e14])
                  · rw [Finset.mem_singleton.mp he']
                    exact isSafeEdge_contigPrefix (by simp [e35]) (by simp [e35]),
                  fun e he => by
                    rcases Finset.mem_insert.mp he with rfl | he'
                    · exact hc14
                    · rw [Finset.mem_singleton.mp he']; exact hc35⟩
            | false =>
              exact Or.inl (five_false_of_w7 (m := m) (by omega) hcR hNNR hgeR hcolR
                [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩),
                 (⟨2, by decide⟩, ⟨5, by decide⟩)] (by decide) (by
                  intro p hp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl
                  · exact hc03
                  · exact hc14
                  · exact hc25))

/-- General all-$n$ diagonal upper bound `R_{\mathrm{nn}}(n) \le 4n - 6` for `5 ≤ n`. -/
theorem hasMonoNonNestedMatching_four_mul_sub_six_aux (n : ℕ) (hn : 5 ≤ n) :
    HasMonoNonNestedMatching (4 * n - 6) n :=
  hasMonoNonNestedMatching_of_row (r := 5) (by decide) hasNonNestedRamsey_five n hn

end Arxiv.«2511.02892»
