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

public import NonNestedMatching.CertData

/-!
# Exact diagonal Ramsey upper bounds for $1 \le n \le 5$

Proves:
- `pair_isNonNestedMatching` : reusable two-edge non-nested matching constructor
- `hasMonoNonNestedMatching_one` : `HasMonoNonNestedMatching 2 1`
- `hasMonoNonNestedMatching_two` : `HasMonoNonNestedMatching 5 2`
- `hasMonoNonNestedMatching_three` : `HasMonoNonNestedMatching 8 3`
- `hasMonoNonNestedMatching_four` : `HasMonoNonNestedMatching 11 4`
- `hasMonoNonNestedMatching_five_of_offdiag34` :
  `HasNonNestedRamsey 10 3 4 → HasMonoNonNestedMatching 14 5`
-/

@[expose] public section

namespace Arxiv.«2511.02892»

/-- Explicit two-edge non-nested matching `{e, f}` from endpoint order and disjointness. -/
theorem pair_isNonNestedMatching {α : Type*} [LinearOrder α] {e f : α × α}
    (he : e.1 < e.2) (hf : f.1 < f.2) (h1 : e.1 < f.1) (h2 : e.2 < f.2)
    (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) :
    ({e, f} : Finset (α × α)).card = 2 ∧ IsNonNestedMatching ({e, f} : Finset (α × α)) := by
  have hne : e ≠ f := fun h => ne_of_lt h1 (congrArg Prod.fst h)
  refine ⟨Finset.card_pair hne, ?_⟩
  rw [isNonNestedMatching_iff_right_strictMono]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact he
    · rw [Finset.mem_singleton.mp hx']; exact hf
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · rw [Finset.mem_singleton.mp hy']
      exact ⟨ne_of_lt h1, h12, h21, ne_of_lt h2⟩
    · rw [Finset.mem_singleton.mp hx']
      exact ⟨(ne_of_lt h1).symm, h21.symm, h12.symm, (ne_of_lt h2).symm⟩
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
      exact absurd rfl hxy
  · intro x hx y hy hlt
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd hlt (lt_irrefl _)
    · rw [Finset.mem_singleton.mp hy']; exact h2
    · rw [Finset.mem_singleton.mp hx'] at hlt; exact absurd h1 (lt_asymm hlt)
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hlt
      exact absurd hlt (lt_irrefl _)

/-- WLOG colour symmetry: it suffices to prove `HasMonoNonNestedMatching m n` for colourings with
`c e₀ = false` on a chosen reference pair `e₀`. -/
theorem hasMonoNonNestedMatching_wlog_false {m n : ℕ} (e₀ : Fin m × Fin m)
    (h : ∀ c : Fin m × Fin m → Bool, c e₀ = false →
      ∃ M : Finset (Fin m × Fin m),
        M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b) :
    HasMonoNonNestedMatching m n := by
  intro c
  cases hc₀ : c e₀ with
  | false => exact h c hc₀
  | true =>
    obtain ⟨M, hcard, hNN, b, hb⟩ := h (fun e => !(c e)) (by simp [hc₀])
    refine ⟨M, hcard, hNN, !b, fun e he => ?_⟩
    have hce := hb e he
    cases hval : c e <;> cases b <;> simp_all

/-- Wrap the off-diagonal conclusion at `(n, n)` into the existential diagonal conclusion. -/
private theorem mono_of_or {m n : ℕ} {c : Fin m × Fin m → Bool}
    (h : (∃ M : Finset (Fin m × Fin m),
          M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = false) ∨
         (∃ M : Finset (Fin m × Fin m),
          M.card = n ∧ IsNonNestedMatching M ∧ ∀ e ∈ M, c e = true)) :
    ∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b := by
  rcases h with ⟨M, hc, hNN, hb⟩ | ⟨M, hc, hNN, hb⟩
  · exact ⟨M, hc, hNN, false, hb⟩
  · exact ⟨M, hc, hNN, true, hb⟩

/-- Lift a monochromatic matching of `revColoring c` back to `c`. -/
private theorem mono_of_revColoring {m n : ℕ} {c : Fin m × Fin m → Bool}
    (h : ∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, revColoring c e = b) :
    ∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b := by
  obtain ⟨M, hcard, hNN, b, hb⟩ := h
  obtain ⟨hc', hNN'⟩ := hNN.image_revEdge
  refine ⟨M.image revEdge, hc'.trans hcard, hNN', b, fun e he => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  exact hb p hp

private theorem exists_false_of_not_all {α : Type*} {l : List α} {p : α → Bool}
    (h : ¬ l.all p = true) : ∃ x ∈ l, p x = false := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    cases hpa : p a with
    | false => exact ⟨a, List.mem_cons.mpr (Or.inl rfl), hpa⟩
    | true =>
      have hrest : ¬ rest.all p = true := by
        intro hr
        apply h
        simp [List.all_cons, hpa, hr]
      obtain ⟨x, hx, hpx⟩ := ih hrest
      exact ⟨x, List.mem_cons.mpr (Or.inr hx), hpx⟩

/-! ## `n = 1` and `n = 2` -/

theorem hasMonoNonNestedMatching_one : HasMonoNonNestedMatching 2 1 := by
  intro c
  let e₀ : Fin 2 × Fin 2 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  exact ⟨{e₀}, Finset.card_singleton e₀, isNonNestedMatching_singleton (by decide),
    c e₀, fun e he => (Finset.mem_singleton.mp he) ▸ rfl⟩

theorem hasMonoNonNestedMatching_two : HasMonoNonNestedMatching 5 2 := by
  apply hasMonoNonNestedMatching_wlog_false ((⟨0, by decide⟩, ⟨2, by decide⟩) : Fin 5 × Fin 5)
  intro c hc02
  apply mono_of_or
  refine verifyCertTree_sound tree_5_2_ok (fun e he => ?_) (by simp [fixedT_5_2])
  simp only [fixedF_5_2, List.mem_singleton] at he
  exact he ▸ hc02

/-! ## Safe-3 boundary forcing (`n ≥ 3`) -/

/-- The five safe-3 left boundary pairs `(0,1), (0,2), (1,2), (0,3), (1,3)` on `Fin m` (`4 ≤ m`). -/
def leftFive (m : ℕ) (hm : 4 ≤ m) : List (Fin m × Fin m) :=
  [(⟨0, by omega⟩, ⟨1, by omega⟩),
   (⟨0, by omega⟩, ⟨2, by omega⟩),
   (⟨1, by omega⟩, ⟨2, by omega⟩),
   (⟨0, by omega⟩, ⟨3, by omega⟩),
   (⟨1, by omega⟩, ⟨3, by omega⟩)]

private theorem mono_of_safe_opp {m n : ℕ} {c : Fin m × Fin m → Bool}
    (hn : 1 ≤ n) (S : Finset (Fin m)) (hm' : (Sᶜ).card = m - 3)
    (hPrev : HasMonoNonNestedMatching (m - 3) (n - 1))
    {e₁ e₂ : Fin m × Fin m} (hlt₁ : e₁.1 < e₁.2) (hlt₂ : e₂.1 < e₂.2)
    (hs₁ : IsSafeEdge S e₁) (hs₂ : IsSafeEdge S e₂) (hne : c e₁ ≠ c e₂) :
    ∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b := by
  have hRem : HasNonNestedRamsey (m - 3) (n - 1) (n - 1) :=
    (hasMonoNonNestedMatching_iff_diag (m - 3) (n - 1)).mp hPrev
  apply mono_of_or
  cases hc₁ : c e₁ <;> cases hc₂ : c e₂
  · exact absurd (hc₁.trans hc₂.symm) hne
  · exact safe_subset_reduction (k := n) (n := n) (a := 1) (b := 1) S hm' hn hn hRem
      ⟨{e₁}, Finset.card_singleton e₁, isNonNestedMatching_singleton hlt₁,
        fun e he => (Finset.mem_singleton.mp he) ▸ hs₁,
        fun e he => (Finset.mem_singleton.mp he) ▸ hc₁⟩
      ⟨{e₂}, Finset.card_singleton e₂, isNonNestedMatching_singleton hlt₂,
        fun e he => (Finset.mem_singleton.mp he) ▸ hs₂,
        fun e he => (Finset.mem_singleton.mp he) ▸ hc₂⟩
  · exact safe_subset_reduction (k := n) (n := n) (a := 1) (b := 1) S hm' hn hn hRem
      ⟨{e₂}, Finset.card_singleton e₂, isNonNestedMatching_singleton hlt₂,
        fun e he => (Finset.mem_singleton.mp he) ▸ hs₂,
        fun e he => (Finset.mem_singleton.mp he) ▸ hc₂⟩
      ⟨{e₁}, Finset.card_singleton e₁, isNonNestedMatching_singleton hlt₁,
        fun e he => (Finset.mem_singleton.mp he) ▸ hs₁,
        fun e he => (Finset.mem_singleton.mp he) ▸ hc₁⟩
  · exact absurd (hc₁.trans hc₂.symm) hne

/-- Either `c` has a monochromatic `n`-matching via Safe-3 reduction, or all five edges of
`leftFive m hm` share the colour of `(0, 1)`. -/
theorem safe3_force_left {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    (hPrev : HasMonoNonNestedMatching (m - 3) (n - 1)) (c : Fin m × Fin m → Bool) :
    (∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b) ∨
    (∀ e ∈ leftFive m hm, c e = c (⟨0, by omega⟩, ⟨1, by omega⟩)) := by
  let e01 : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let e02 : Fin m × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let e12 : Fin m × Fin m := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let e03 : Fin m × Fin m := (⟨0, by omega⟩, ⟨3, by omega⟩)
  let e13 : Fin m × Fin m := (⟨1, by omega⟩, ⟨3, by omega⟩)
  have hc1 : ((contigPrefix m 3)ᶜ).card = m - 3 := card_compl_contigPrefix (by omega)
  have hc2 : ((singleHolePrefix m 3 2)ᶜ).card = m - 3 :=
    card_compl_singleHolePrefix (by omega) (by omega)
  have hs01_1 : IsSafeEdge (contigPrefix m 3) e01 :=
    isSafeEdge_contigPrefix (by simp [e01]) (by simp [e01])
  have hs02_1 : IsSafeEdge (contigPrefix m 3) e02 :=
    isSafeEdge_contigPrefix (by simp [e02]) (by simp [e02])
  have hs12_1 : IsSafeEdge (contigPrefix m 3) e12 :=
    isSafeEdge_contigPrefix (by simp [e12]) (by simp [e12])
  have hs01_2 : IsSafeEdge (singleHolePrefix m 3 2) e01 :=
    isSafeEdge_singleHolePrefix (by omega) (by simp [e01]) (by simp [e01]) (by simp [e01])
  have hs03_2 : IsSafeEdge (singleHolePrefix m 3 2) e03 :=
    isSafeEdge_singleHolePrefix (by omega) (by simp [e03]) (by simp [e03]) (by simp [e03])
  have hs13_2 : IsSafeEdge (singleHolePrefix m 3 2) e13 :=
    isSafeEdge_singleHolePrefix (by omega) (by simp [e13]) (by simp [e13]) (by simp [e13])
  by_cases h02 : c e02 = c e01
  · by_cases h12 : c e12 = c e01
    · by_cases h03 : c e03 = c e01
      · by_cases h13 : c e13 = c e01
        · refine Or.inr (fun e he => ?_)
          simp only [leftFive, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact h02
          · exact h12
          · exact h03
          · exact h13
        · exact Or.inl (mono_of_safe_opp hn _ hc2 hPrev (Fin.lt_def.mpr (by simp [e13]))
            (Fin.lt_def.mpr (by simp [e01])) hs13_2 hs01_2 h13)
      · exact Or.inl (mono_of_safe_opp hn _ hc2 hPrev (Fin.lt_def.mpr (by simp [e03]))
          (Fin.lt_def.mpr (by simp [e01])) hs03_2 hs01_2 h03)
    · exact Or.inl (mono_of_safe_opp hn _ hc1 hPrev (Fin.lt_def.mpr (by simp [e12]))
        (Fin.lt_def.mpr (by simp [e01])) hs12_1 hs01_1 h12)
  · exact Or.inl (mono_of_safe_opp hn _ hc1 hPrev (Fin.lt_def.mpr (by simp [e02]))
      (Fin.lt_def.mpr (by simp [e01])) hs02_1 hs01_1 h02)

/-- Right-end mirror of `safe3_force_left` via `revColoring`. -/
theorem safe3_force_right {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    (hPrev : HasMonoNonNestedMatching (m - 3) (n - 1)) (c : Fin m × Fin m → Bool) :
    (∃ M : Finset (Fin m × Fin m),
      M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b) ∨
    (∀ e ∈ (leftFive m hm).map revEdge,
      c e = c (revEdge (⟨0, by omega⟩, ⟨1, by omega⟩))) := by
  rcases safe3_force_left hm hn hPrev (revColoring c) with hMono | hEq
  · exact Or.inl (mono_of_revColoring hMono)
  · refine Or.inr (fun e he => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hEq p hp

/-! ## `n = 3` (`m = 8`) and `n = 4` (`m = 11`) -/

theorem hasMonoNonNestedMatching_three : HasMonoNonNestedMatching 8 3 := by
  apply hasMonoNonNestedMatching_wlog_false ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 8 × Fin 8)
  intro c hc01
  rcases safe3_force_left (m := 8) (n := 3) (by decide) (by decide)
      hasMonoNonNestedMatching_two c with hM | hL
  · exact hM
  rcases safe3_force_right (m := 8) (n := 3) (by decide) (by decide)
      hasMonoNonNestedMatching_two c with hM | hR
  · exact hM
  have hF : ∀ e ∈ fixedF_8_3_opp, c e = false := by
    have hsub : fixedF_8_3_opp.all (fun e => decide (e ∈ leftFive 8 (by decide))) = true := by
      decide
    intro e he
    exact (hL e (of_decide_eq_true (List.all_eq_true.mp hsub e he))).trans hc01
  cases hcR : c (revEdge ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 8 × Fin 8)) with
  | false =>
    have h67_mem : ((⟨6, by decide⟩, ⟨7, by decide⟩) : Fin 8 × Fin 8) ∈
        (leftFive 8 (by decide)).map revEdge := by decide
    have h67 : c (⟨6, by decide⟩, ⟨7, by decide⟩) = false := (hR _ h67_mem).trans hcR
    let w : List (Fin 8 × Fin 8) :=
      [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
       (⟨6, by decide⟩, ⟨7, by decide⟩)]
    obtain ⟨M, hcM, hNN, hb⟩ := checkLeaf_sound (r := 3) (es := w) (fixed := w) (c := c)
      (b := false) (by decide) (by
        intro e he
        simp only [w, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hF _ (by decide)
        · exact hF _ (by decide)
        · exact h67)
    exact ⟨M, hcM, hNN, false, hb⟩
  | true =>
    have hT : ∀ e ∈ fixedT_8_3_opp, c e = true := by
      have hsub : fixedT_8_3_opp.all
          (fun e => decide (e ∈ (leftFive 8 (by decide)).map revEdge)) = true := by decide
      intro e he
      exact (hR e (of_decide_eq_true (List.all_eq_true.mp hsub e he))).trans hcR
    exact mono_of_or (verifyCertTree_sound tree_8_3_opp_ok hF hT)

theorem hasMonoNonNestedMatching_four : HasMonoNonNestedMatching 11 4 := by
  apply hasMonoNonNestedMatching_wlog_false ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 11 × Fin 11)
  intro c hc01
  rcases safe3_force_left (m := 11) (n := 4) (by decide) (by decide)
      hasMonoNonNestedMatching_three c with hM | hL
  · exact hM
  rcases safe3_force_right (m := 11) (n := 4) (by decide) (by decide)
      hasMonoNonNestedMatching_three c with hM | hR
  · exact hM
  have hF : ∀ e ∈ fixedF_11_4_opp_c, c e = false := by
    have hsub : fixedF_11_4_opp_c.all
        (fun e => decide (e ∈ leftFive 11 (by decide))) = true := by decide
    intro e he
    exact (hL e (of_decide_eq_true (List.all_eq_true.mp hsub e he))).trans hc01
  cases hcR : c (revEdge ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 11 × Fin 11)) with
  | false =>
    have hRmem : ∀ e ∈ fixedT_11_4_opp_c, c e = false := by
      have hsub : fixedT_11_4_opp_c.all
          (fun e => decide (e ∈ (leftFive 11 (by decide)).map revEdge)) = true := by decide
      intro e he
      exact (hR e (of_decide_eq_true (List.all_eq_true.mp hsub e he))).trans hcR
    let w : List (Fin 11 × Fin 11) :=
      [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
       (⟨7, by decide⟩, ⟨9, by decide⟩), (⟨8, by decide⟩, ⟨10, by decide⟩)]
    obtain ⟨M, hcM, hNN, hb⟩ := checkLeaf_sound (r := 4) (es := w) (fixed := w) (c := c)
      (b := false) (by decide) (by
        intro e he
        simp only [w, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hF _ (by decide)
        · exact hF _ (by decide)
        · exact hRmem _ (by decide)
        · exact hRmem _ (by decide))
    exact ⟨M, hcM, hNN, false, hb⟩
  | true =>
    have hT : ∀ e ∈ fixedT_11_4_opp_c, c e = true := by
      have hsub : fixedT_11_4_opp_c.all
          (fun e => decide (e ∈ (leftFive 11 (by decide)).map revEdge)) = true := by decide
      intro e he
      exact (hR e (of_decide_eq_true (List.all_eq_true.mp hsub e he))).trans hcR
    exact mono_of_or (verifyCertTree_sound tree_11_4_opp_c_ok hF hT)

/-! ## `n = 5` (`m = 14`, given `HasNonNestedRamsey 10 3 4`) -/

private theorem force_e23_14 (h34 : HasNonNestedRamsey 10 3 4) (c : Fin 14 × Fin 14 → Bool)
    (hL : ∀ e ∈ leftFive 14 (by decide), c e = c (⟨0, by decide⟩, ⟨1, by decide⟩)) :
    (∃ M : Finset (Fin 14 × Fin 14),
      M.card = 5 ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b) ∨
    c (⟨2, by decide⟩, ⟨3, by decide⟩) = c (⟨0, by decide⟩, ⟨1, by decide⟩) := by
  let e01 : Fin 14 × Fin 14 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let e02 : Fin 14 × Fin 14 := (⟨0, by decide⟩, ⟨2, by decide⟩)
  let e13 : Fin 14 × Fin 14 := (⟨1, by decide⟩, ⟨3, by decide⟩)
  let e23 : Fin 14 × Fin 14 := (⟨2, by decide⟩, ⟨3, by decide⟩)
  by_cases h23 : c e23 = c e01
  · exact Or.inr h23
  · refine Or.inl (mono_of_or ?_)
    have hc02 : c e02 = c e01 := hL e02 (by decide)
    have hc13 : c e13 = c e01 := hL e13 (by decide)
    have hc4 : ((contigPrefix 14 4)ᶜ).card = 10 := card_compl_contigPrefix (by decide)
    obtain ⟨hcard2, hNN2⟩ := pair_isNonNestedMatching (e := e02) (f := e13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hs02 : IsSafeEdge (contigPrefix 14 4) e02 := isSafeEdge_contigPrefix (by decide) (by decide)
    have hs13 : IsSafeEdge (contigPrefix 14 4) e13 := isSafeEdge_contigPrefix (by decide) (by decide)
    have hs23 : IsSafeEdge (contigPrefix 14 4) e23 := isSafeEdge_contigPrefix (by decide) (by decide)
    have hsPair : ∀ e ∈ ({e02, e13} : Finset (Fin 14 × Fin 14)),
        IsSafeEdge (contigPrefix 14 4) e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hs02
      · exact (Finset.mem_singleton.mp he') ▸ hs13
    cases hb0 : c e01 <;> cases hb23 : c e23
    · exact absurd (hb23.trans hb0.symm) h23
    · have hcol2 : ∀ e ∈ ({e02, e13} : Finset (Fin 14 × Fin 14)), c e = false := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hc02.trans hb0
        · rw [Finset.mem_singleton.mp he']; exact hc13.trans hb0
      exact safe_subset_reduction (k := 5) (n := 5) (a := 2) (b := 1)
        (contigPrefix 14 4) hc4 (by decide) (by decide)
        h34 ⟨{e02, e13}, hcard2, hNN2, hsPair, hcol2⟩
        ⟨{e23}, Finset.card_singleton e23, isNonNestedMatching_singleton (by decide),
          fun e he => (Finset.mem_singleton.mp he) ▸ hs23,
          fun e he => (Finset.mem_singleton.mp he) ▸ hb23⟩
    · have hcol2 : ∀ e ∈ ({e02, e13} : Finset (Fin 14 × Fin 14)), c e = true := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hc02.trans hb0
        · rw [Finset.mem_singleton.mp he']; exact hc13.trans hb0
      exact safe_subset_reduction (k := 5) (n := 5) (a := 1) (b := 2)
        (contigPrefix 14 4) hc4 (by decide) (by decide)
        h34.symm
        ⟨{e23}, Finset.card_singleton e23, isNonNestedMatching_singleton (by decide),
          fun e he => (Finset.mem_singleton.mp he) ▸ hs23,
          fun e he => (Finset.mem_singleton.mp he) ▸ hb23⟩
        ⟨{e02, e13}, hcard2, hNN2, hsPair, hcol2⟩
    · exact absurd (hb23.trans hb0.symm) h23

/-- Exact `m = 14, n = 5` upper bound, parameterized by `HasNonNestedRamsey 10 3 4`. -/
theorem hasMonoNonNestedMatching_five_of_offdiag34 (h34 : HasNonNestedRamsey 10 3 4) :
    HasMonoNonNestedMatching 14 5 := by
  apply hasMonoNonNestedMatching_wlog_false ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 14 × Fin 14)
  intro c hc01
  rcases safe3_force_left (m := 14) (n := 5) (by decide) (by decide)
      hasMonoNonNestedMatching_four c with hM | hL
  · exact hM
  rcases safe3_force_right (m := 14) (n := 5) (by decide) (by decide)
      hasMonoNonNestedMatching_four c with hM | hR
  · exact hM
  rcases force_e23_14 h34 c hL with hM | h23
  · exact hM
  have hRevL : ∀ p ∈ leftFive 14 (by decide),
      revColoring c p = revColoring c (⟨0, by decide⟩, ⟨1, by decide⟩) :=
    fun p hp => hR (revEdge p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases force_e23_14 h34 (revColoring c) hRevL with hM | h1011
  · exact mono_of_revColoring hM
  let leftSix : List (Fin 14 × Fin 14) :=
    (⟨2, by decide⟩, ⟨3, by decide⟩) :: leftFive 14 (by decide)
  have hLeftSix : ∀ e ∈ leftSix, c e = false := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact h23.trans hc01
    · exact (hL e he').trans hc01
  have hRightSix : ∀ e ∈ leftSix.map revEdge,
      c e = c (revEdge ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 14 × Fin 14)) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h1011
    · exact hR (revEdge p) (List.mem_map.mpr ⟨p, hp', rfl⟩)
  have hF_opp : ∀ e ∈ fixedF_14_5_opp, c e = false := by
    have hsub : fixedF_14_5_opp.all (fun e => decide (e ∈ leftSix)) = true := by decide
    intro e he
    exact hLeftSix e (of_decide_eq_true (List.all_eq_true.mp hsub e he))
  cases hcR : c (revEdge ((⟨0, by decide⟩, ⟨1, by decide⟩) : Fin 14 × Fin 14)) with
  | true =>
    have hT_opp : ∀ e ∈ fixedT_14_5_opp, c e = true := by
      have hsub : fixedT_14_5_opp.all
          (fun e => decide (e ∈ leftSix.map revEdge)) = true := by decide
      intro e he
      exact (hRightSix e (of_decide_eq_true (List.all_eq_true.mp hsub e he))).trans hcR
    exact mono_of_or (verifyCertTree_sound tree_14_5_opp_ok hF_opp hT_opp)
  | false =>
    have hF_same : ∀ e ∈ fixedF_14_5_same, c e = false := by
      have hsub : fixedF_14_5_same.all
          (fun e => decide (e ∈ leftSix ++ leftSix.map revEdge)) = true := by decide
      intro e he
      have hmem := of_decide_eq_true (List.all_eq_true.mp hsub e he)
      rcases List.mem_append.mp hmem with hmL | hmR
      · exact hLeftSix e hmL
      · exact (hRightSix e hmR).trans hcR
    by_cases hMidAll : fixedT_14_5_same.all (fun e => c e) = true
    · have hT_same : ∀ e ∈ fixedT_14_5_same, c e = true :=
        fun e he => List.all_eq_true.mp hMidAll e he
      exact mono_of_or (verifyCertTree_sound tree_14_5_same_ok hF_same hT_same)
    · obtain ⟨em, hem_mem, hem_false⟩ := exists_false_of_not_all hMidAll
      let mkW : Fin 14 × Fin 14 → List (Fin 14 × Fin 14) := fun x =>
        [(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
         x, (⟨10, by decide⟩, ⟨12, by decide⟩), (⟨11, by decide⟩, ⟨13, by decide⟩)]
      have hmid_ok : fixedT_14_5_same.all (fun x => checkLeaf 5 (mkW x) (mkW x)) = true := by
        decide
      have hw_ok : checkLeaf 5 (mkW em) (mkW em) = true :=
        List.all_eq_true.mp hmid_ok em hem_mem
      obtain ⟨M, hcM, hNN, hb⟩ := checkLeaf_sound (r := 5) (es := mkW em) (fixed := mkW em)
        (c := c) (b := false) hw_ok (by
          intro e he
          simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · exact hF_same _ (by decide)
          · exact hF_same _ (by decide)
          · exact hem_false
          · exact hF_same _ (by decide)
          · exact hF_same _ (by decide))
      exact ⟨M, hcM, hNN, false, hb⟩

end Arxiv.«2511.02892»
