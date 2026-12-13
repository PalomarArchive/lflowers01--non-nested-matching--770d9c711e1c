# Off-Diagonal Ordered Ramsey Numbers, Improved General Upper Bounds, and Safe-Subset Horizon Obstructions for Non-Nested Matchings

**Author:** Lucas Flowers (Purdue University, West Lafayette, IN, USA; `flower58@purdue.edu`)  
**Date:** December 13, 2026  
**2020 Mathematics Subject Classification:** Primary `05C55`; Secondary `05C70`, `68V20`  
**arXiv Categories:** `math.CO`, `cs.LO`  
**Keywords:** Ramsey theory, ordered graphs, non-nested matchings, queue layouts, Lean 4, formal verification  
**AI Assistance Note:** Under the direction of the human author (who takes sole responsibility for the content), `gemini-4-carbon` (Google DeepMind, via T3 Code's emulated Antigravity driver) carried out literature screening, finite certificate search, proof construction, Lean 4 formalization, standalone Python verification, and manuscript drafting; `gemini-4-neon` (Google DeepMind) executed separate read-only prior-art and fallback editorial review audits; and `gpt-6.2-sol` (OpenAI Codex CLI) executed read-only pre-submission editorial review; see Section 10.

---

## Abstract

Order the vertices of Kₘ as 1 < … < m. Disjoint edges ij (i < j) and st (s < t) are nested if i < s < t < j or s < i < j < t. Let R*(k, n) be the least m so every 2-colouring of E(Kₘ) has a red non-nested k-matching or blue non-nested n-matching, and set R_nn(n) = R*(n, n). We prove R_nn(n) = 3n − 1 for 1 ≤ n ≤ 5, prove the two-colour infinite off-diagonal families R*(4, n) = 2n + 3 (n ≥ 4), R*(5, n) = 2n + 4 (n ≥ 5), and R*(k, n) = 2n + k − 1 (1 ≤ k ≤ 5, k ≤ n), and deduce R_nn(n) ≤ 4n − 6 for n ≥ 5 (so 3n − 1 ≤ R_nn(n) ≤ max(3n − 1, 4n − 6) for n ≥ 1) via off-diagonal row lifting. On G_polar(n) (n ≥ 3, 3n − 1 vertices), we prove 2(a + b) ≤ |S| for colour-independent safe red/blue matchings on every |S| ≤ n − 2, excluding non-empty reductions obeying |S| ≤ min(2a + b, a + 2b) at any fixed horizon H via n ≥ H + 2. The six Ramsey theorems and 2(a + b) ≤ |S| are verified in Lean 4 (v4.36.0, Mathlib v4.36.0) with zero `sorry` or `native_decide` in `Solution.lean` and `NonNestedMatching/*.lean`, settling two-colour rows k = 4, 5 of Conjecture 2.8 of Barát, Gyárfás, and Tóth (2024) and independently proving the 4n − 6 bound reported after Frankl, Kovács, Ködmön, Szabó, and Zólomy.

---

## 1. Introduction

In a classical theorem of Ramsey theory, Cockayne and Lorimer [4] proved that for integers 1 ≤ k ≤ n, the least integer m such that every red/blue edge-colouring of Kₘ contains a red k-matching or a blue n-matching is 2n + k − 1, giving 3n − 1 on the diagonal k = n. When the vertex set of Kₘ is equipped with a linear order 1 < 2 < … < m, two independent edges e = (i, j) (i < j) and f = (s, t) (s < t) fall into one of three ordered relative positions: *separated* (j < s or t < i), *crossing* (i < s < j < t or s < i < t < j), or *nested* (i < s < t < j or s < i < j < t). A matching is *non-nested* if no two of its edges are nested; equivalently, its edges form a 1-queue layout in the sense of graph drawing, or a 1221-avoiding partial matching.

Barát, Gyárfás, and Tóth [3] initiated the systematic study of monochromatic pattern-avoiding matchings in ordered complete graphs. Writing R*(k, n) for the least m such that every red/blue colouring of the ordered Kₘ contains a red non-nested k-matching or a blue non-nested n-matching, and R_nn(n) = R*(n, n) on the diagonal, they observed that the unordered Cockayne–Lorimer construction yields R_nn(n) ≥ 3n − 1 and R*(k, n) ≥ 2n + k − 1 for 1 ≤ k ≤ n, proved R*(2, n) = 2n + 1 for n ≥ 2 ([3, Theorem 2.9]), R*(3, n) = 2n + 2 for n ≥ 3 ([3, Theorem 2.10]), and the crossing-matching bound R_nn(n) ≤ 4n − 3 for n ≥ 2 ([3, Theorem 2.18]), and posed two central conjectures:

- **Conjecture 2.5 of [3]** (proposed by Barát as Problem 1.1 in Onderko's workshop collection [1], which states the elementary bounds 3n − 1 ≤ R_nn(n) ≤ 4n − 2, describes an informal improvement by a small constant, and reports small-case checks through n = 5 or 6, and catalogued in `google-deepmind/formal-conjectures` [8]): R_nn(n) = 3n − 1 for every n ≥ 1.
- **Conjecture 2.8 of [3]** (specialized from t colours to t = 2 colours): R*(k, n) = 2n + k − 1 for all 1 ≤ k ≤ n.

Unlike non-crossing and non-separated matchings, where 3n − 1 follows cleanly by short inductive arguments [3, Theorems 2.12 and 2.15], non-nested matchings resist direct vertex-deletion inductions even for small n, and the full diagonal Conjecture 2.5 remains open.

In this paper we combine safe-subset deletion with single-hole prefix cascades and kernel-verified finite decision trees to establish three main Ramsey theorems (comprising six declarations audited by `comparator.json`) and a companion safe-horizon inequality in Lean 4 (`v4.36.0`) with Mathlib (`v4.36.0`, arXiv categories `math.CO` and `cs.LO`). Throughout our Lean formalization, vertices of Kₘ are indexed by Fin m = {0, …, m − 1}, red corresponds to `false`, and blue corresponds to `true`.

**Theorem 1.1** (*Exact diagonal values for 1 ≤ n ≤ 5*). For every integer n with 1 ≤ n ≤ 5, the least m ∈ ℕ satisfying `HasMonoNonNestedMatching m n` is 3n − 1; that is, R_nn(n) = 3n − 1 for 1 ≤ n ≤ 5 (R_nn(1) = 2, R_nn(2) = 5, R_nn(3) = 8, R_nn(4) = 11, and R_nn(5) = 14, formalized as `ramsey_non_nested.variants.three_mul_sub_one_le_five`).

**Theorem 1.2** (*Infinite off-diagonal families for 1 ≤ k ≤ 5*). The two-colour specialization of Conjecture 2.8 of Barát, Gyárfás, and Tóth [3] holds for all 1 ≤ k ≤ 5 and k ≤ n:
- (i) For every n ≥ 4, R*(4, n) = 2n + 3 (`ramsey_non_nested_offdiag_four`).
- (ii) For every n ≥ 5, R*(5, n) = 2n + 4 (`ramsey_non_nested_offdiag_five`).
- (iii) Unified across 1 ≤ k ≤ 5 and k ≤ n, R*(k, n) = 2n + k − 1 (`ramsey_non_nested_offdiag_le_five`).

**Theorem 1.3** (*General diagonal bounds*).
- (i) For every integer n ≥ 5, every 2-colouring of the ordered complete graph on 4n − 6 vertices contains a monochromatic non-nested matching of size n; thus R_nn(n) ≤ 4n − 6 (`hasMonoNonNestedMatching_four_mul_sub_six`).
- (ii) For every integer n ≥ 1, 3n − 1 ≤ R_nn(n) ≤ max(3n − 1, 4n − 6) (`ramsey_non_nested_bounds`).

**Theorem 1.4** (*Polarized safe-horizon obstruction*). For every integer n ≥ 3, let G_polar(n) be the 2-colouring `polarColoring n` on Fin(3n − 1) defined in Definition 5.1. Under the colour-independent safety predicate `IsSafeEdge S` of Definition 3.1(1), for every subset S ⊆ Fin(3n − 1) with |S| ≤ n − 2, every safe red non-nested matching M_R in S (a = |M_R|) and every safe blue non-nested matching M_B in S (b = |M_B|) satisfy

> 2(a + b) ≤ |S|   (`polarized_safe_horizon_obstruction`).

As an arithmetic consequence (derived in Section 5), no non-empty subset S with |S| ≤ n − 2 on G_polar(n) satisfies the decrement inequality |S| ≤ min(2a + b, a + 2b), excluding a universal initial step of this colour-independent safe-subset kind at any fixed horizon H by taking n ≥ H + 2.

**Prior work and scope of contribution.** The lower bounds R_nn(n) ≥ 3n − 1 and R*(k, n) ≥ 2n + k − 1 are classical from Cockayne and Lorimer [4] and noted in [3, Section 2.2]; the exact two-colour rows k = 2, 3 and hence R_nn(n) = 3n − 1 for n ≤ 3 were proved in [3, Theorems 2.9–2.10], and upstream `NonNestedMatching.lean` [8] formalized the definitions and proved n = 1. Finite diagonal checks without Lean formalization were previously reported through n = 5 or 6 in [1], with a lower-bound colouring witness at (n, m) = (6, 16) in [14], across 12 finite (k, ℓ) pairs (3 diagonal for n = 4, 5, 6 and 9 strictly off-diagonal) via PySAT in [15], and for 4 ≤ n ≤ 7 via SAT/DRAT certificates in [12]; we make no priority claim on finite n ≤ 5 (n = 6, 7 are externally SAT/DRAT-checked by Kogaion [12] outside this Lean package's exact diagonal range and remain unformalized in Lean, while n ≥ 8 remains open overall), where Theorem 1.1 establishes 1 ≤ n ≤ 5 in Lean 4 without `native_decide` to supply the base cases for our infinite off-diagonal inductions. In [2, Section 3.2, pp. 14–15], Barát, Freschi, and Tóth reported as secondary source an unpublished personal communication [9] of Frankl, Kovács, Ködmön, Szabó, and Zólomy improving the constant 3 in 4n − 3 to 6 (without a published proof or explicit n-threshold; n ≥ 5 is the applicable domain), and proved conditionally on their single-colour Turán Conjecture 2.6 that R_nn(n) ≤ (2 + √3)n [2, Lemma 3.3]. Plain Turán Conjecture 2.6 has since been proved for k = 3, 4 by Jandhyala [11] (who also refuted its strong form at k = 4), proved in Lean 4 for k = 3 by Geng [10], and disproved for all k ≥ 5 by de Castro [5] (with positive excess for all m ≥ 2k + 1 and Θ(k²) excess for m ≥ 2k + 2⌊(k + 1)/3⌋ − 3), blocking the conditional Turán route to (2 + √3)n. Related works address 3-colour counterexamples on K₁₀ [6, 13], size-two Ramsey multiplicity [16], and crossing matchings [7]; full provenance details appear in Section 8.

---

## 2. Definitions and Conventions

We record the conventions fixed by `Challenge.lean` and the shared definitions module (`Defs.lean` in `NonNestedMatching/`), which match the upstream module `FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean` [8] token-for-token on all shared definitions.

**Definition 2.1.** Let (α, <) be a linear order.
1. Two ordered pairs e = (e₁, e₂) and f = (f₁, f₂) in α × α are *nested* (`Nested e f`) if `(e₁ < f₁ ∧ f₂ < e₂) ∨ (f₁ < e₁ ∧ e₂ < f₂)`.
2. A finite set M ⊆ α × α is a *matching* (`IsMatching M`) if e₁ < e₂ for every e ∈ M, and for all e, f ∈ M with e ≠ f, all four endpoint inequalities e₁ ≠ f₁, e₁ ≠ f₂, e₂ ≠ f₁, and e₂ ≠ f₂ hold.
3. A finite set M ⊆ α × α is a *non-nested matching* (`IsNonNestedMatching M`) if `IsMatching M` holds and `¬ Nested e f` holds for all e, f ∈ M.
4. For m, k, n ∈ ℕ, write Fin m = {0, 1, …, m − 1} with its canonical order (order-isomorphic to {1, …, m} via i ↦ i + 1). A 2-colouring is a function c : Fin m × Fin m → Bool, identifying `false` with *red* and `true` with *blue*. The predicate `HasNonNestedRamsey m k n` asserts that for every colouring c, there exists a non-nested matching M on Fin m either of size k with c(e) = `false` on M, or of size n with c(e) = `true` on M. The diagonal predicate `HasMonoNonNestedMatching m n` asserts that for every c, there exist M and b ∈ Bool with |M| = n, `IsNonNestedMatching M`, and c(e) = b on M.
5. For integers k, n ≥ 1, R*(k, n) and R_nn(n) = R*(n, n) denote the least elements m ∈ ℕ of `{m | HasNonNestedRamsey m k n}` and `{m | HasMonoNonNestedMatching m n}`, respectively.

Several encoding conventions merit explicit note. Because `IsMatching M` enforces e₁ < e₂ on every e ∈ M, self-loops (i, i) and lower-triangular pairs (j, i) (j > i) can never belong to M; hence values of c at pairs with ¬(i < j) are never read (verified formally in `Audit.lean` via `hasMonoNonNestedMatching_iff_upperTri` and `hasNonNestedRamsey_iff_upperTri`). Likewise, at e = f, `Nested e e` is false by irreflexivity of <, so quantifying over all e, f ∈ M coincides with quantifying over distinct pairs. All expressions in ℕ are guarded against truncated subtraction: for the empty matching M = ∅, n = 0 witnesses `HasMonoNonNestedMatching m 0` for every m ≥ 0, while for the off-diagonal predicate k = 0 witnesses `HasNonNestedRamsey m 0 n` and n = 0 witnesses `HasNonNestedRamsey m k 0` for all m, k, n ≥ 0; accordingly, headline theorems impose 1 ≤ n and 1 ≤ k ≤ n. In Theorem 1.3(i), 4n − 6 is stated for n ≥ 5 (since 4n − 6 < 3n − 1 for 1 ≤ n ≤ 4), while max_ℕ(3n − 1, 4n − 6) = max_ℤ(3n − 1, 4n − 6) holds for every n ≥ 1.

**Lemma 2.2** (*Endpoint co-monotonicity*). Over any linear order (α, <), a finite set M ⊆ α × α satisfies `IsNonNestedMatching M` if and only if `IsMatching M` holds and for all e, f ∈ M, e₁ < f₁ implies e₂ < f₂ (`isNonNestedMatching_iff_right_strictMono`).

*Proof.* Suppose `IsNonNestedMatching M` holds and let e, f ∈ M satisfy e₁ < f₁. Then e ≠ f, so matching disjointness yields e₂ ≠ f₂. By trichotomy of <, either e₂ < f₂ or f₂ < e₂; the latter gives e₁ < f₁ ∧ f₂ < e₂, contradicting `¬ Nested e f`. Conversely, suppose `IsMatching M` holds and e₁ < f₁ ⇒ e₂ < f₂ for all e, f ∈ M. If `Nested e f` held for some e, f ∈ M, then either e₁ < f₁ ∧ f₂ < e₂ or f₁ < e₁ ∧ e₂ < f₂, each contradicting strict monotonicity of the right endpoints. ∎

**Proposition 2.3** (*Sorted-endpoint parameterization*). Over any linear order (α, <) and any k ∈ ℕ, a finite set M ⊆ α × α satisfies |M| = k and `IsNonNestedMatching M` if and only if there exist strictly increasing maps u, v : Fin k → α such that u(i) < v(i) for all i, u(i) ≠ v(j) for all i, j, and M = {(u(i), v(i)) : i ∈ Fin k} (`card_and_isNonNestedMatching_iff_exists_strictMono`).

*Proof.* If |M| = k and `IsNonNestedMatching M`, the left-coordinate map e ↦ e₁ is injective on M by `IsMatching M`, so L = {e₁ : e ∈ M} has size k. Enumerating L in strictly increasing order produces u : Fin k → α; assigning v(i) to be the partner of u(i) in M gives u(i) < v(i), u(i) ≠ v(j) for all i, j (by u(i) < v(i) when i = j and matching disjointness when i ≠ j), and v strictly increasing by Lemma 2.2. Conversely, given strictly increasing u, v with u(i) < v(i) and u(i) ≠ v(j), injectivity of u makes i ↦ (u(i), v(i)) injective, so its image M has cardinality k; for i ≠ j, u(i) ≠ u(j), v(i) ≠ v(j), u(i) ≠ v(j), and v(i) ≠ u(j) hold, and u(i) < u(j) ⇔ i < j ⇒ v(i) < v(j) yields `IsNonNestedMatching M` by Lemma 2.2. ∎

**Lemma 2.4** (*Symmetries and order liftings*).
- (i) (*Strict-monotone lifting and host monotonicity*) Any strictly increasing map φ : α → β between linear orders maps a non-nested matching M on α bijectively to a non-nested matching φ_* M = {(φ(u), φ(v)) : (u, v) ∈ M} of the same cardinality. In particular, m ≤ m′ implies host monotonicity for both Ramsey predicates.
- (ii) (*Diagonal equivalence and colour-flip symmetry*) For all m, k, n ∈ ℕ, `HasMonoNonNestedMatching m n ↔ HasNonNestedRamsey m n n`, and `HasNonNestedRamsey m k n ↔ HasNonNestedRamsey m n k`.
- (iii) (*Order-reversal duality*) On Fin m, define ρ(x) = m − 1 − x and `revEdge(u, v) = (ρ(v), ρ(u))`. Then `revEdge` is an involution preserving upper-triangularity (u < v ⇔ ρ(v) < ρ(u)), cardinality, and `IsNonNestedMatching`, so c and c^rev(e) = c(revEdge(e)) have identical monochromatic non-nested matching numbers in each colour.

*Proof.* For (i), strict monotonicity of φ implies injectivity on α and on α × α, preserves e₁ < e₂ and 4-way endpoint inequality, and satisfies φ(e₁) < φ(f₁) ⇔ e₁ < f₁ ⇒ e₂ < f₂ ⇒ φ(e₂) < φ(f₂), so Lemma 2.2 applies; restricting any colouring on Fin m′ along the inclusion Fin m ↪ Fin m′ yields host monotonicity. Part (ii) follows on splitting b ∈ {`false`, `true`} and negating c ↦ ¬c. For (iii), ρ(ρ(x)) = x and ρ(x) < ρ(y) ⇔ y < x; hence u < v ⇔ ρ(v) < ρ(u), and `Nested (revEdge e) (revEdge f) ↔ Nested e f` by reversing strict inequalities. ∎

**Proposition 2.5** (*Cockayne–Lorimer [4]; cf. [3, Section 2.2]*). For all integers k, n ≥ 1 and m < 2n + k − 1, `¬ HasNonNestedRamsey m k n` holds (`not_hasNonNestedRamsey_of_lt`); hence 2n + k − 1 is a lower bound on `{m | HasNonNestedRamsey m k n}`, and 3n − 1 is a lower bound on `{m | HasMonoNonNestedMatching m n}`.

*Proof.* Define c : Fin m × Fin m → Bool by `c(i, j) = decide(k − 1 ≤ i)`. Let M be any monochromatic matching (nested or not) on Fin m. If c(e) = `false` for all e ∈ M, then every (i, j) ∈ M satisfies i < k − 1; since distinct edges of M have distinct left endpoints, |M| ≤ |{i ∈ Fin m : i < k − 1}| ≤ k − 1 < k. If c(e) = `true` for all e ∈ M, then every (i, j) ∈ M satisfies k − 1 ≤ i < j < m; hence all 2|M| endpoints of M are pairwise distinct elements of {i ∈ Fin m : k − 1 ≤ i}, whose cardinality in ordinary integer arithmetic is max(0, m − k + 1) ≤ (2n + k − 2) − k + 1 = 2n − 1 (since 2n − 1 ≥ 1 > 0), giving 2|M| ≤ 2n − 1 and |M| ≤ n − 1 < n. Setting k = n via Lemma 2.4(ii) yields the diagonal bound m ≥ 3n − 1. ∎

---

## 3. Safe-Subset Reductions and Exact Diagonal Values for n ≤ 5

To reduce host graphs inductively without creating nested cross-conflicts, we formalize a general safe-subset deletion principle and combine it with a reflective kernel decision-tree verifier.

**Definition 3.1** (*Safe edges and prefixes*). Let m ∈ ℕ and S ⊆ Fin m.
1. An ordered pair e = (u, v) ∈ Fin m × Fin m is *safe in S* (`IsSafeEdge S e`) if u ∈ S, v ∈ S, and for all x, y ∉ S with x < y, `¬ Nested e (x, y)`.
2. For s ∈ ℕ, the *contiguous prefix* is `contigPrefix(m, s) = {x ∈ Fin m : x < s}`.
3. For p, s ∈ ℕ, the *single-hole prefix* is `singleHolePrefix(m, s, p) = {x ∈ Fin m : x ≤ s ∧ x ≠ p}`.

**Lemma 3.2** (*Safe-subset union and reduction*). Let S ⊆ Fin m with |Sᶜ| = m′, and let a ≤ k and b ≤ n (`IsNonNestedMatching.union_of_safe` and `safe_subset_reduction`).
- (i) If M₁ and M₂ are non-nested matchings on Fin m such that every e ∈ M₁ is safe in S and every f ∈ M₂ has f₁, f₂ ∉ S, then M₁ ∪ M₂ is a non-nested matching of cardinality |M₁| + |M₂|.
- (ii) Suppose `HasNonNestedRamsey m′ (k − a) (n − b)` holds. For any colouring c on Fin m, if S supports both a red non-nested a-matching of S-safe edges and a blue non-nested b-matching of S-safe edges, then c admits either a red non-nested k-matching or a blue non-nested n-matching on Fin m.

*Proof.* For (i), all endpoints of M₁ lie in S and all endpoints of M₂ lie in Sᶜ, so M₁ and M₂ are edge- and vertex-disjoint (|M₁ ∪ M₂| = |M₁| + |M₂|), and for any e ∈ M₁ and f ∈ M₂ we have f₁ < f₂ with f₁, f₂ ∉ S, whence `¬ Nested e f` by `IsSafeEdge S e`. For (ii), enumerate Sᶜ in strictly increasing order via φ : Fin m′ → Fin m. Applying `HasNonNestedRamsey m′ (k − a) (n − b)` to (p, q) ↦ c(φ(p), φ(q)) and lifting along φ via Lemma 2.4(i) produces either a red (k − a)-matching or a blue (n − b)-matching in Sᶜ; taking its union with the safe red a-matching or safe blue b-matching in S concludes by (i). ∎

**Lemma 3.3** (*Contiguous and single-hole prefix safety*). Let m ∈ ℕ (`isSafeEdge_contigPrefix` and `isSafeEdge_singleHolePrefix`).
- (i) If s ≤ m, then |(contigPrefix(m, s))ᶜ| = m − s, and every pair e = (u, v) with u < s and v < s is safe in `contigPrefix(m, s)`. Consequently (`union_split`), if M₁, M₂ are non-nested matchings with e₂ < t for all e ∈ M₁ and t ≤ f₁ for all f ∈ M₂, then M₁ ∪ M₂ is a non-nested matching of size |M₁| + |M₂|.
- (ii) If p ≤ s < m, then |(singleHolePrefix(m, s, p))ᶜ| = m − s, and every pair e = (u, v) satisfying u < p, v ≤ s, and v ≠ p is safe in `singleHolePrefix(m, s, p)`.

*Proof.* In (i), `contigPrefix(m, s)` has s elements, so its complement has m − s elements; if u, v < s and x < y satisfy x, y ≥ s, then u, v < s ≤ x < y, excluding both nesting orders. Applying Lemma 3.2(i) with S = `contigPrefix(m, t)` gives `union_split`. In (ii), `singleHolePrefix(m, s, p)` = {0, …, s} ∖ {p} has (s + 1) − 1 = s elements, leaving m − s elements in Sᶜ = {p} ∪ {s + 1, …, m − 1}. For any x < y in Sᶜ, x ≥ p forces y > p and hence y > s ≥ v, ruling out u < x < y < v, while u < p ≤ x rules out x < u < v < y. ∎

To discharge the finite base cases in Lean, the module `NonNestedMatching/CertEngine.lean` defines an inductive decision-tree type `CertTree m` with constructors `leaf color edges` and `branch u v onFalse onTrue`, evaluated by pure structural recursion in `verifyCertTree` via `decide` in the Lean 4 kernel without `native_decide`.

**Proposition 3.4** (*Soundness of the reflective tree verifier*). Let t : CertTree(m) and let `fixedF` and `fixedT` be lists of pairs in Fin m × Fin m. If `verifyCertTree k n t fixedF fixedT = true`, then every colouring c with c(e) = `false` on `fixedF` and c(e) = `true` on `fixedT` admits either a red non-nested k-matching or a blue non-nested n-matching (`checkLeaf_sound` and `verifyCertTree_sound`).

*Proof.* At a leaf `leaf b es`, `checkLeaf r es fixed` checks |es| = r, e₁ < e₂ and e ∈ `fixed` for every e ∈ es, and `OrderedDisjointPair` (e₁ < f₁, e₂ < f₂, e₁ ≠ f₂, e₂ ≠ f₁) for every ordered pair along es. Strict left-endpoint order prevents duplicate elements in es, so `es.toFinset` has size r, is monochromatic of colour b, and satisfies Lemma 2.2. Inductively, at `branch u v onF onT`, splitting on c(u, v) ∈ {`false`, `true`} prepends (u, v) to `fixedF` or `fixedT` and invokes the corresponding subtree. ∎

**Lemma 3.5** (*Safe-3 boundary forcing and n = 5 reduction*). Let m ≥ 4 and n ≥ 1, and define `leftFive(m) = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]` (`safe3_force_left`, `safe3_force_right`, and `hasMonoNonNestedMatching_five_of_offdiag34`).
- (i) If `HasMonoNonNestedMatching (m − 3) (n − 1)` holds, then for every colouring c on Fin m, either c admits a monochromatic non-nested n-matching, or c(e) = c(0, 1) for all e ∈ `leftFive(m)` (and symmetrically c(revEdge(e)) = c(m − 2, m − 1) for all e ∈ `leftFive(m)`).
- (ii) If `HasNonNestedRamsey 10 3 4` holds, then `HasMonoNonNestedMatching 14 5` holds.

*Proof.* For (i), the pairs (0, 1), (0, 2), and (1, 2) are safe in S₁ = `contigPrefix(m, 3)` = {0, 1, 2}, while (0, 1), (0, 3), and (1, 3) are safe in S₂ = `singleHolePrefix(m, 3, 2)` = {0, 1, 3} by Lemma 3.3. If any e ∈ `leftFive(m)` has c(e) ≠ c(0, 1), then {e} and {(0, 1)} form safe (1, 1)-matchings inside S₁ or S₂, reducing (m, n, n) to (m − 3, n − 1, n − 1) by Lemma 3.2(ii). Applying this to c^rev via Lemma 2.4(iii) forces the five mirrored right-end edges.

For (ii), let m = 14 and n = 5, and assume c(0, 1) = `false` by colour-flip symmetry. Given `HasMonoNonNestedMatching 11 4` (proved from n = 3 below), part (i) either finishes or forces `leftFive(14)` to `false` and its mirror to c(12, 13). Next, inside S₄ = `contigPrefix(14, 4)` = {0, 1, 2, 3} (|S₄ᶜ| = 10), if c(2, 3) ≠ c(0, 1) then {(0, 2), (1, 3)} and {(2, 3)} form safe (2, 1)- or (1, 2)-matchings, reducing (14, 5, 5) to `HasNonNestedRamsey 10 3 4` (or its colour flip). Symmetrically c(10, 11) = c(12, 13), so {0, 1, 2, 3} is a red K₄ and {10, 11, 12, 13} is a monochromatic K₄ of colour c(12, 13) (12 forced edges). If c(12, 13) = `true`, Proposition 3.4 applied to `tree_14_5_opp` (630 leaves, Table 1) finishes. If c(12, 13) = `false`, then any edge x = (u, v) in {4, 5, 6, 7, 8, 9} with c(x) = `false` immediately yields the red non-nested 5-matching {(0, 2), (1, 3), x, (10, 12), (11, 13)}; otherwise all 15 edges on {4, …, 9} are `true` (27 forced edges total) and `tree_14_5_same` (35 leaves, Table 1) finishes. ∎

**Table 1.** Kernel-verified decision-tree certificates in module `CertData.lean` of `NonNestedMatching/` (evaluated via `by decide` without `native_decide`; 745 leaves and 1,485 nodes total).

| Lean declaration | (m, n) branch | Fixed F | Fixed T | Leaves | Nodes | Depth |
|:---|:---|---:|---:|---:|---:|---:|
| `tree_5_2_ok` | (5, 2) WLOG c(0, 2) = `false` | 1 | 0 | 5 | 9 | 4 |
| `tree_8_3_opp_ok` | (8, 3) opposite-colour ends | 5 | 5 | 8 | 15 | 5 |
| `tree_11_4_opp_c_ok` | (11, 4) opposite-colour (Var. C) | 5 | 5 | 67 | 133 | 16 |
| `tree_14_5_same_ok` | (14, 5) same-colour + blue K₆ | 12 | 15 | 35 | 69 | 13 |
| `tree_14_5_opp_ok` | (14, 5) opposite-colour K₄'s | 6 | 6 | 630 | 1,259 | 27 |
| **Total** | | | | **745** | **1,485** | |

**Theorem 3.6** (*Restatement of Theorem 1.1*). For every 1 ≤ n ≤ 5, R_nn(n) = 3n − 1.

*Proof.* Proposition 2.5 gives the lower bound 3n − 1 for every n ≥ 1, so it suffices to establish `HasMonoNonNestedMatching (3n − 1) n` for n = 1, 2, 3, 4, 5.

- *Case n = 1 (m = 2).* The singleton {(0, 1)} is a monochromatic non-nested 1-matching.
- *Case n = 2 (m = 5).* Assume c(0, 2) = `false` by colour symmetry. Along the 5-cycle (0, 2)–(1, 3)–(2, 4)–(0, 3)–(1, 4), in which consecutive edges are vertex-disjoint and cross: if c(1, 3) = `false`, take {(0, 2), (1, 3)}; else if c(1, 4) = `false`, take {(0, 2), (1, 4)}; else c(1, 3) = c(1, 4) = `true`, so if c(0, 3) = `true` take {(0, 3), (1, 4)}, while if c(0, 3) = `false` then c(2, 4) = `false` gives {(0, 3), (2, 4)} and c(2, 4) = `true` gives {(1, 3), (2, 4)} (verified in `tree_5_2_ok`).
- *Case n = 3 (m = 8).* Assume c(0, 1) = `false` by colour symmetry and apply Lemma 3.5(i) at target (m, n) = (8, 3), using the n − 1 = 2 result `HasMonoNonNestedMatching 5 2` just established on K₅ (m − 3 = 5). If one of the safe-3 reductions fires, we obtain a monochromatic non-nested 3-matching directly; conditional on those safe-3 reductions having failed to finish, {(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)} are forced to `false` and {(4, 6), (4, 7), (5, 6), (5, 7), (6, 7)} are forced to c(6, 7). Under that forced boundary configuration, if c(6, 7) = `false`, then {(0, 2), (1, 3), (6, 7)} is a red non-nested 3-matching; if c(6, 7) = `true`, splitting on (1, 4), (2, 5), (2, 6), (1, 5), (3, 6) closes in 8 leaves (`tree_8_3_opp_ok`):
  - If c(1, 4) = `false`: c(2, 5) = `false` gives red {(0, 3), (1, 4), (2, 5)}; else c(2, 6) = `false` gives red {(0, 3), (1, 4), (2, 6)}; else c(1, 5) = `true` gives blue {(1, 5), (2, 6), (4, 7)}; else c(3, 6) = `false` gives red {(0, 2), (1, 5), (3, 6)} and c(3, 6) = `true` gives blue {(2, 5), (3, 6), (4, 7)}.
  - If c(1, 4) = `true`: c(2, 5) = `true` gives blue {(1, 4), (2, 5), (6, 7)}; else c(3, 6) = `false` gives red {(0, 1), (2, 5), (3, 6)} and c(3, 6) = `true` gives blue {(1, 4), (3, 6), (5, 7)}.
- *Case n = 4 (m = 11).* Assume c(0, 1) = `false` by colour symmetry and apply Lemma 3.5(i) at target (m, n) = (11, 4), using the n − 1 = 3 result `HasMonoNonNestedMatching 8 3` on K₈ (m − 3 = 8). If a safe-3 reduction fires, we are done; conditional on those safe-3 reductions having failed to finish, `leftFive(11)` is forced to `false` and its right-end mirror {(7, 9), (7, 10), (8, 9), (8, 10), (9, 10)} is forced to c(9, 10). Under this forced boundary configuration, if c(9, 10) = `false`, then {(0, 2), (1, 3), (7, 9), (8, 10)} is a red non-nested 4-matching; if c(9, 10) = `true`, Proposition 3.4 applied to `tree_11_4_opp_c_ok` (67 pure-matching leaves, Table 1) closes.
- *Case n = 5 (m = 14).* Proposition 4.2 below proves `HasNonNestedRamsey (2n + 2) 3 n` for all n ≥ 3 using only the cases n ∈ {1, 2, 3} already established above; specializing to n = 4 gives `HasNonNestedRamsey 10 3 4`, which discharges n = 5 by Lemma 3.5(ii). ∎

---

## 4. Infinite Off-Diagonal Families and General Upper Bounds

We now establish the infinite off-diagonal families R*(k, n) = 2n + k − 1 for 1 ≤ k ≤ 5 and lift row r = 5 to the diagonal upper bound 4n − 6.

**Lemma 4.1** (*K₄ safe-prefix cascade*). Let m ≥ 4, k ≥ 2, and n ≥ 1, and assume that `HasNonNestedRamsey (m − 2) k (n − 1)`, `HasNonNestedRamsey (m − 3) (k − 1) (n − 1)`, and `HasNonNestedRamsey (m − 4) (k − 2) (n − 1)` all hold. Then for every colouring c on Fin m, either c satisfies the (k, n) Ramsey conclusion, or all six edges of {0, 1, 2, 3} have colour `false` (`k4_has_true_reduces`).

*Proof.* Inspect the six edges of {0, 1, 2, 3} in order:
1. If c(0, 1) = `true`, S = `contigPrefix(m, 2)` = {0, 1} gives a safe (0, 1)-reduction to (m − 2, k, n − 1) by Lemmas 3.2 and 3.3(i).
2. Otherwise c(0, 1) = `false`. If c(0, 2) = `true` or c(1, 2) = `true`, S = `contigPrefix(m, 3)` = {0, 1, 2} gives a safe (1, 1)-reduction via {(0, 1)} and the blue edge to (m − 3, k − 1, n − 1).
3. Otherwise, if c(0, 3) = `true` or c(1, 3) = `true`, S = `singleHolePrefix(m, 3, 2)` = {0, 1, 3} gives a safe (1, 1)-reduction via {(0, 1)} and the blue edge to (m − 3, k − 1, n − 1) by Lemma 3.3(ii).
4. Otherwise c(0, 2) = c(1, 3) = `false`. If c(2, 3) = `true`, S = `contigPrefix(m, 4)` = {0, 1, 2, 3} gives a safe (2, 1)-reduction via M_R = {(0, 2), (1, 3)} and M_B = {(2, 3)} to (m − 4, k − 2, n − 1).

If none of (1)–(4) fires, all six edges of {0, 1, 2, 3} are `false`. ∎

**Proposition 4.2** (*Rows k = 1, 2, 3 and R_nn(5) ≤ 14*). Formalized as `hasNonNestedRamsey_one`, `hasNonNestedRamsey_two`, `hasNonNestedRamsey_three`, and `hasMonoNonNestedMatching_five`:
- (i) `HasNonNestedRamsey (2n) 1 n` holds for all n ≥ 0.
- (ii) `HasNonNestedRamsey (2n + 1) 2 n` holds for all n ≥ 2 [3, Theorem 2.9].
- (iii) `HasNonNestedRamsey (2n + 2) 3 n` holds for all n ≥ 3 [3, Theorem 2.10].
- (iv) `HasMonoNonNestedMatching 14 5` holds.

*Proof.* For (i), n = 0 is witnessed by ∅; for n + 1 (m = 2n + 2), either c(0, 1) = `false` gives {(0, 1)} or peeling `contigPrefix(m, 2)` reduces (1, n + 1) to (1, n) on 2n vertices. For (ii), induct on n = 2 + d: the base d = 0 (m = 5) is the n = 2 case of Theorem 3.6, and for n = 3 + d (m = 2n + 1), Lemma 4.1 either reduces to (2(n − 1) + 1, 2, n − 1), (2(n − 1), 1, n − 1), or (2(n − 1) − 1, 0, n − 1) (witnessed by ∅), or forces {0, 1, 2, 3} to `false`, yielding {(0, 2), (1, 3)}. For (iii), induct on n = 3 + d: the base d = 0 (m = 8) is the n = 3 case of Theorem 3.6, and for n = 4 + d (m = 2n + 2 ≥ 10), applying Lemma 4.1 to both c and c^rev either reduces to n − 1 (using rows 3, 2, 1) or forces c(0, 2) = c(1, 3) = c(m − 2, m − 1) = `false`, yielding {(0, 2), (1, 3), (m − 2, m − 1)} via `union_split` at t = 4 ≤ m − 2. Finally, setting n = 4 in (iii) gives `HasNonNestedRamsey 10 3 4`, proving (iv) by Lemma 3.5(ii). ∎

**Theorem 4.3** (*Exact off-diagonal row k = 4*). For every integer n ≥ 4, R*(4, n) = 2n + 3 (`ramsey_non_nested_offdiag_four`).

*Proof.* Proposition 2.5 gives R*(4, n) ≥ 2n + 3. We prove `HasNonNestedRamsey (2n + 3) 4 n` by induction on n = 4 + d. At d = 0 (n = 4, m = 11), this is the n = 4 case of Theorem 3.6. For the step n = 5 + d, set m = 2n + 3 ≥ 13. Because m − 2 = 2(n − 1) + 3, m − 3 = 2(n − 1) + 2, and m − 4 = 2(n − 1) + 1, the hypotheses of Lemma 4.1 hold by the induction hypothesis and Proposition 4.2(ii)–(iii). Applying Lemma 4.1 to c and to c^rev either finishes by induction or forces all six edges of {0, 1, 2, 3} and of {m − 4, m − 3, m − 2, m − 1} to `false`. Since m − 4 ≥ 9 > 4, Lemma 3.3(i) (`union_split` at t = 4) combines {(0, 2), (1, 3)} and {(m − 4, m − 2), (m − 3, m − 1)} into a red non-nested 4-matching. ∎

**Figure 1** (*Overview of ordered matching patterns, K₇ prefix cross-edges, and G_polar(n); rendered via TikZ in `paper.pdf`*):
- **(a) Ordered 2-matching patterns on {0, 1, 2, 3}:** separated `{(0, 1), (2, 3)}` (non-nested), crossing `{(0, 2), (1, 3)}` (non-nested), and nested `{(0, 3), (1, 2)}` (forbidden).
- **(b) Prefix K₇ = {0, …, 6} cross-edges for R*(5, n):** forced red clique K₄ = `{0, 1, 2, 3}`, core crossing 3-matching Q* = `{(1, 4), (2, 5), (3, 6)}` (drawn in solid blue as a visual highlight in `paper.pdf`; actual edge colours vary by branch), and auxiliary queried edges `(2, 4)` and `(3, 5)`.
- **(c) Polarized colouring G_polar(n) on Fin(3n − 1) = A ⊔ B ⊔ C (for |S| ≤ n − 2):** A = `[0, n − 2]` (red, |A| = n − 1, ∃ a* ∈ A ∖ S), B = `[n − 1, 2n − 1]` (sum parity, |B| = n + 1, |B ∖ S| ≥ 3), C = `[2n, 3n − 2]` (blue, |C| = n − 1, ∃ c* ∈ C ∖ S), with A × B red, B × C blue, and A × C coloured by `(u + v) mod 2`.

**Table 2.** Exhaustive 9-branch partition on K₇ = {0, …, 6} in the proof of Theorem 4.4, given all-red K₄ = {0, 1, 2, 3} and right-end red 2-matching M_R^suf (32,768 residual K₇ colourings).

| # | Queried cross-edges | Outcome | Prefix S (M_R = {(0, 2), (1, 3)}) or M₅ | Count |
|---:|:---|:---|:---|---:|
| 1 | `(2, 4)=T, (3, 6)=T` | Safe (2, 2) | `{0..6} ∖ {5}`, `M_B = {(2, 4), (3, 6)}` | 8,192 |
| 2 | `(2, 4)=T, (3, 6)=F, (2, 5)=F` | Red M₅ | `{(0, 1), (2, 5), (3, 6)} ∪ M_R^suf` | 4,096 |
| 3 | `(2, 4)=T, (3, 6)=F, (2, 5)=T, (1, 4)=F` | Red M₅ | `{(0, 2), (1, 4), (3, 6)} ∪ M_R^suf` | 2,048 |
| 4 | `(2, 4)=T, (3, 6)=F, (2, 5)=T, (1, 4)=T` | Safe (2, 2) | `{0..5}`, `M_B = {(1, 4), (2, 5)}` | 2,048 |
| 5 | `(2, 4)=F, (3, 5)=F` | Red M₅ | `{(0, 1), (2, 4), (3, 5)} ∪ M_R^suf` | 8,192 |
| 6 | `(2, 4)=F, (3, 5)=T, (3, 6)=F` | Red M₅ | `{(0, 1), (2, 4), (3, 6)} ∪ M_R^suf` | 4,096 |
| 7 | `(2, 4)=F, (3, 5)=T, (3, 6)=T, (2, 5)=T` | Safe (2, 2) | `{0..6} ∖ {4}`, `M_B = {(2, 5), (3, 6)}` | 2,048 |
| 8 | `(2, 4)=F, (3, 5)=T, (3, 6)=T, (2, 5)=F, (1, 4)=T` | Safe (2, 2) | `{0..5}`, `M_B = {(1, 4), (3, 5)}` | 1,024 |
| 9 | `(2, 4)=F, (3, 5)=T, (3, 6)=T, (2, 5)=F, (1, 4)=F` | Red M₅ | `{(0, 3), (1, 4), (2, 5)} ∪ M_R^suf` | 1,024 |

**Theorem 4.4** (*Exact off-diagonal row k = 5*). For every integer n ≥ 5, R*(5, n) = 2n + 4 (`ramsey_non_nested_offdiag_five`).

*Proof.* Proposition 2.5 gives R*(5, n) ≥ 2n + 4. We prove `HasNonNestedRamsey (2n + 4) 5 n` by induction on n = 5 + d. At d = 0 (n = 5, m = 14), this is Proposition 4.2(iv). For the step n = 6 + d, set m = 2n + 4 ≥ 16. Since m − 2 = 2(n − 1) + 4, m − 3 = 2(n − 1) + 3, and m − 4 = 2(n − 1) + 2, Lemma 4.1 applies via the induction hypothesis, Theorem 4.3, and Proposition 4.2(iii). Applying Lemma 4.1 to c and c^rev either completes the step or forces all six edges of {0, 1, 2, 3} and of {m − 4, m − 3, m − 2, m − 1} to `false`, supplying the right-end red 2-matching M_R^suf = {(m − 4, m − 2), (m − 3, m − 1)} with left endpoints at least m − 4 ≥ 12 > 6.

In `NonNestedMatching/OffDiagonal.lean` (`hasNonNestedRamsey_five`), we query the five cross-edges {(1, 4), (2, 4), (2, 5), (3, 5), (3, 6)} inside K₇ = {0, …, 6} according to the nine mutually exclusive branches of Table 2 (partitioning all 2¹⁵ = 32,768 residual colourings of K₇ outside {0, 1, 2, 3}):
- In branches 2, 3, 5, 6, 9, two queried `false` cross-edges combine with a forced `false` edge in {0, 1, 2, 3} to form a red non-nested 3-matching on {0, …, 6}, whose union with M_R^suf (threshold t = 7 ≤ m − 4, Lemma 3.3(i)) is a red non-nested 5-matching.
- In branches 1, 4, 7, 8, two queried `true` cross-edges form a blue non-nested 2-matching M_B inside a 6-element prefix S ∈ {`contigPrefix(m, 6)`, `singleHolePrefix(m, 6, 5)`, `singleHolePrefix(m, 6, 4)`} (|Sᶜ| = m − 6 = 2(n − 2) + 2). By Lemma 3.3, both M_R = {(0, 2), (1, 3)} and M_B consist of S-safe edges (every left endpoint lies strictly below any hole p ∈ {4, 5}), so Lemma 3.2(ii) reduces (5, n) on Fin m to `HasNonNestedRamsey (2(n − 2) + 2) 3 (n − 2)` (Proposition 4.2(iii)).

As a shorter alternate proof not used in the Lean file, one may inspect only the crossing 3-matching Q* = {(1, 4), (2, 5), (3, 6)} (Figure 1(b)): if two edges of Q* are `false`, pairing them with (0, u) for the unused u ∈ {1, 2, 3} and M_R^suf gives a red 5-matching; if two edges of Q* are `true`, taking S = {0, …, 5}, {0, …, 6} ∖ {5}, or {0, …, 6} ∖ {4} respectively gives a safe (2, 2)-reduction to (2(n − 2) + 2, 3, n − 2). ∎

**Corollary 4.5** (*Unified off-diagonal formula for k ≤ 5*). For all integers 1 ≤ k ≤ 5 and k ≤ n, R*(k, n) = 2n + k − 1 (`ramsey_non_nested_offdiag_le_five`).

*Proof.* Combine Proposition 2.5 with Proposition 4.2(i)–(iii) (k = 1, 2, 3), Theorem 4.3 (k = 4), and Theorem 4.4 (k = 5). ∎

**Theorem 4.6** (*Off-Diagonal-to-Diagonal Lifting Principle*). Let r ≥ 1 be an integer such that `HasNonNestedRamsey (2n + r − 1) r n` holds for every n ≥ r. Then `HasNonNestedRamsey (2k + 2ℓ − (r + 1)) k ℓ` holds for all k, ℓ ≥ r; in particular, R_nn(n) ≤ 4n − (r + 1) for every n ≥ r (`hasNonNestedRamsey_of_row` and `hasMonoNonNestedMatching_of_row`).

*Proof.* Proceed by strong induction on s = k + ℓ for k, ℓ ≥ r. If k = r, then 2k + 2ℓ − (r + 1) = 2ℓ + r − 1, which holds by hypothesis; if ℓ = r, then 2k + 2ℓ − (r + 1) = 2k + r − 1, which holds by applying Lemma 2.4(ii) to (r, k). Otherwise k, ℓ ≥ r + 1, so m = 2k + 2ℓ − (r + 1) ≥ 3r + 3 > 2. The adjacent pair e₀ = (0, 1) is safe in S = `contigPrefix(m, 2)` = {0, 1} (|Sᶜ| = m − 2) by Lemma 3.3(i). If c(e₀) = `false`, a safe (1, 0)-reduction via {e₀} and ∅ leaves m − 2 = 2(k − 1) + 2ℓ − (r + 1) for (k − 1, ℓ); if c(e₀) = `true`, a safe (0, 1)-reduction leaves m − 2 = 2k + 2(ℓ − 1) − (r + 1) for (k, ℓ − 1), both covered by the induction hypothesis. Setting k = ℓ = n yields `HasMonoNonNestedMatching (4n − (r + 1)) n`. ∎

**Corollary 4.7** (*Restatement of Theorem 1.3*).
- (i) For every n ≥ 5, `HasMonoNonNestedMatching (4n − 6) n` holds.
- (ii) For every n ≥ 1, 3n − 1 ≤ R_nn(n) ≤ max(3n − 1, 4n − 6).

*Proof.* Part (i) applies Theorem 4.6 at r = 5 using Theorem 4.4. Part (ii) combines Proposition 2.5 with part (i) for n ≥ 5 (where max(3n − 1, 4n − 6) = 4n − 6) and Theorem 3.6 for 1 ≤ n ≤ 4 (where max(3n − 1, 4n − 6) = 3n − 1; at n = 5 both formulas equal 14). ∎

---

## 5. Structure, Sharpness, and Polarized Horizon Obstructions

A natural question is whether a single universal initial step using the colour-independent safety predicate `IsSafeEdge S` of Definition 3.1(1) on a subset of bounded size |S| ≤ H can reduce every colouring on 3n − 1 vertices to an instance (n − a, n − b) obeying the conjectured off-diagonal bound 2 max(n − a, n − b) + min(n − a, n − b) − 1 ≤ (3n − 1) − |S|. Equivalently, such a non-empty subset S must satisfy

> |S| ≤ min(2a + b, a + 2b),

where a = |M_R| and b = |M_B| are the sizes of `IsSafeEdge S` red and blue non-nested matchings in S. For every n ≥ 3, we construct an explicit colouring G_polar(n) on 3n − 1 vertices on which no non-empty subset S with |S| ≤ n − 2 satisfies this decrement inequality; taking n ≥ H + 2 excludes a universal initial step of this particular colour-independent kind at any fixed horizon H, without ruling out colour-dependent safety criteria, stronger residual bounds, or arguments that inspect global colouring structure before reducing.

**Definition 5.1** (*Polarized colouring*). For n ≥ 3, partition Fin(3n − 1) = A ⊔ B ⊔ C into discrete intervals A = [0, n − 2] (|A| = n − 1), B = [n − 1, 2n − 1] (|B| = n + 1), and C = [2n, 3n − 2] (|C| = n − 1), as depicted in Figure 1(c). Define G_polar(n) (`polarColoring n`) on pairs e = (u, v) (u < v) by:
- `false` (red) if u < n − 1 and v < 2n (`e ∈ A × (A ∪ B)`),
- `true` (blue) if n − 1 ≤ u and 2n ≤ v (`e ∈ (B ∪ C) × C`),
- `decide((u + v) mod 2 = 1)` otherwise (`e ∈ (A × C) ∪ (B × B)`).

**Lemma 5.2** (*Safe-edge block confinement*). Let n ≥ 3 and let S ⊆ Fin(3n − 1) satisfy |S| ≤ n − 2. For every e = (u, v) with u < v and `IsSafeEdge S e`, either v < n − 1 (so u, v ∈ A) or 2n ≤ u (so u, v ∈ C) (`isSafeEdge_polar_blocks`).

*Proof.* Suppose for contradiction that n − 1 ≤ v and u < 2n. Since |A| = |C| = n − 1 > |S|, there exist a* ∈ A ∖ S and c* ∈ C ∖ S. We distinguish four cases:
1. u < n − 1 and 2n ≤ v (e ∈ A × C): since |B| = n + 1 ≥ |S| + 3, B ∖ S contains at least two elements b₁ < b₂; then u < n − 1 ≤ b₁ < b₂ < 2n ≤ v, so e encloses (b₁, b₂), contradicting `IsSafeEdge S e`.
2. u < n − 1 and v < 2n (e ∈ A × B): the prefix [0, v] has size v + 1 ≥ n ≥ |S| + 2, so [0, v] ∖ S contains w₁ < w₂. Since u, v ∈ S, w₁ ≠ u and w₂ ≠ v. If w₁ < u, then w₁ < u < v < 2n ≤ c* so (w₁, c*) encloses e; if u < w₁, then u < w₁ < w₂ < v so e encloses (w₁, w₂).
3. n − 1 ≤ u and 2n ≤ v (e ∈ B × C): symmetrically, [u, 3n − 2] has size (3n − 1) − u ≥ n ≥ |S| + 2, so [u, 3n − 2] ∖ S contains w₁ < w₂; if v < w₂, then (a*, w₂) encloses e, whereas if w₂ < v, then e encloses (w₁, w₂).
4. n − 1 ≤ u and v < 2n (e ∈ B × B): a* < n − 1 ≤ u < v < 2n ≤ c*, so (a*, c*) encloses e. ∎

**Theorem 5.3** (*Restatement of Theorem 1.4*). For every n ≥ 3 and every S ⊆ Fin(3n − 1) with |S| ≤ n − 2, any safe red non-nested matching M_R in S and safe blue non-nested matching M_B in S on G_polar(n) satisfy 2(|M_R| + |M_B|) ≤ |S| (`polarized_safe_horizon_obstruction`).

*Proof.* Set S_A = S ∩ A and S_C = S ∩ C. For every e ∈ M_R, Lemma 5.2 places e in A² or C²; because c_polar is `true` throughout C² whereas c_polar(e) = `false`, both endpoints of e lie in S_A. Symmetrically, because c_polar is `false` throughout A², both endpoints of every e ∈ M_B lie in S_C. Since a matching in a vertex set X saturates 2|M| distinct vertices of X, we obtain 2|M_R| ≤ |S_A| and 2|M_B| ≤ |S_C|. As S_A ∩ S_C = ∅ and S_A ∪ S_C ⊆ S, 2(|M_R| + |M_B|) ≤ |S_A| + |S_C| ≤ |S| (exported in Lean as `polarized_safe_horizon_obstruction`). As a prose consequence, whenever 1 ≤ |S| ≤ n − 2, min(2a + b, a + 2b) ≤ (3/2)(a + b) ≤ (3/4)|S| < |S|, so |S| ≤ min(2a + b, a + 2b) fails. ∎

**Remark 5.4** (*Informal companion observations and finite checks*). Three companion observations (not formalized in Lean; finite instances checked in `verify/verify_nonnested_ramsey.py` for the parameter ranges specified below) clarify the sharpness of Sections 4 and 5:
- (a) *G_polar(n) avoids the hypotheses of Barát–Gyárfás–Tóth Theorem 2.6.* Theorem 2.6 of [3, p. 6] yields a monochromatic non-nested n-matching on 3n − 1 vertices whenever a colouring contains a clique K_{2n−1} in one colour or a spanning biclique K_{n−1, 2n} in the other (with colour swapping allowed). For every n ≥ 3, G_polar(n) avoids both hypotheses in both colours. Parity colouring on B bounds monochromatic cliques inside B by ⌈(n + 1)/2⌉: a red clique avoiding C has size at most (n − 1) + ⌈(n + 1)/2⌉ ≤ 2n − 2 and a red clique meeting C contains at most one vertex of C and misses B, giving size at most n < 2n − 1; symmetrically, a blue clique avoiding A has size at most ⌈(n + 1)/2⌉ + (n − 1) ≤ 2n − 2 and a blue clique meeting A contains at most one vertex of A and misses B, giving size at most n < 2n − 1. In any spanning K_{n−1, 2n} every vertex has degree at least n − 1, whereas vertex 0 ∈ A has blue degree ⌊(n − 1)/2⌋ < n − 1 (odd vertices in C) and vertex 3n − 2 ∈ C has red degree ⌈(n − 1)/2⌉ < n − 1 (even-sum partners in A), excluding spanning K_{n−1, 2n} in blue and red respectively (checked in `verify_nonnested_ramsey.py` for n ≤ 7, with exhaustive clique/biclique scans for 3 ≤ n ≤ 6).
- (b) *Finite horizon thresholds on G_polar(n).* Block confinement (Lemma 5.2) fails at |S| = n − 1: S = {0, …, n − 3, n − 1} makes (0, n − 1) ∈ A × B safe (since Sᶜ ∩ [0, n − 1] = {n − 2} contains at most one vertex). Note that b > 0 already occurs at |S| = n for n ≥ 4 (e.g., at n = 4, S = {0, 1, 9, 10} has safe red (0, 1) and safe blue (9, 10) with 2(a + b) = 4 ≤ |S|). At |S| = n + 1, the contiguous prefix S = {0, …, n} violates 2(a + b) ≤ |S| for every n ≥ 3: (n − 1, n) ∈ B × B has odd sum 2n − 1 (b ≥ 1), while S supports a safe red non-nested matching of size a = ⌈n/2⌉ (pairing (0, 1), … and, for odd n = 2r + 1, replacing the tail with crossing (2r − 2, 2r), (2r − 1, 2r + 1) ∈ A × B), giving 2(a + b) ≥ n + 2 > |S|. Exhaustive checks in `verify_nonnested_ramsey.py` confirm that n + 1 is the least size violating 2(a + b) ≤ |S| and that qualifying diagonal reductions (1 ≤ a, b ≤ n − 1 and |S| ≤ min(2a + b, a + 2b)) begin at |S| = 4, 7, 8 for n ∈ {3, 4, 5} (default `--selfcheck`) and at |S| = 11, 12 for n = 6, 7 (`--polar-n67`), providing finite evidence consistent with 2n − 1 − (n mod 2) across 3 ≤ n ≤ 7.
- (c) *All-subset blocking colouring on K₁₁ and coefficient frontier.* On K₁₁ (n = 4), colouring only the eight pairs `E_blue = {(2, 10), (3, 9), (3, 10), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7)}` blue and all remaining 47 edges red avoids monochromatic K₇ (every blue clique has size ≤ 3, and Fin 11 partitions into 6 blue cliques {0}, {1}, {2, 10}, {3, 9}, {4, 8}, {5, 6, 7} bounding red cliques by 6) and spanning K_{3, 8} in both colours (vertices 0 and 1 have blue degree 0 < 3, excluding a spanning blue K_{3, 8}, while any spanning red K_{3, 8} has its 3-vertex side equal to a union of blue connected components, whose sizes are 1, 1, 4, 5 and never sum to 3). Across all 1,969 subsets S ⊆ Fin 11 with 3 ≤ |S| ≤ 9, zero subsets satisfy 1 ≤ a, b ≤ 3 and |S| ≤ min(2a + b, a + 2b) (all 1,969 subsets and K₇/K_{3, 8} avoidance checked in `verify_nonnested_ramsey.py`). Finally, Proposition 2.5 shows that none of the linear coefficients (2, 1, −1) in R*(k, n) = 2n + k − 1 can be lowered, while Theorem 4.6 shows that advancing exact row r lowers the diagonal bound to 4n − (r + 1).

---

## 6. Formalization

### 6.1. Comparator Boundary and Module Architecture

The formalization is verified in Lean 4 (`v4.36.0`) against Mathlib (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). To keep memory bounded during kernel replay without umbrella imports, `Challenge.lean` and the shared definitions module `NonNestedMatching/Defs.lean` replace the upstream wrapper (`FormalConjecturesUtil`) with seven targeted `Mathlib.*` modules, while matching the upstream file `FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean` character-for-character on every shared definition (1,597 characters, zero diffs, placed in canonical namespace `NonNestedMatching` in place of upstream `Arxiv.«2511.02892»` for `lean4export`/`comparator` compatibility). Furthermore, `Solution.lean` directly imports the eight proof submodules under `NonNestedMatching/` and does not import `Challenge.lean`; compatibility between the problem specification (where `Challenge.lean` carries six permitted `sorry` statement stubs) and the proof is audited externally by `leanprover/comparator` via `comparator.json`, which selects all six declarations in `Solution.lean` with permitted axioms restricted to `propext`, `Classical.choice`, and `Quot.sound`, and with zero `sorry` and zero `native_decide` across `Solution.lean`, `NonNestedMatching.lean`, `NonNestedMatching/*.lean`, and `Audit.lean`.

**Table 3.** Alignment between numbered manuscript statements and Lean 4 declarations in namespace `NonNestedMatching`.

| Paper item | Lean 4 declaration(s) | Module | Tier |
|:---|:---|:---|:---|
| Thm. 1.1 / Thm. 3.6 | `ramsey_non_nested.variants.three_mul_sub_one_le_five` | `Solution` | Comparator |
| Thm. 1.2(i) / Thm. 4.3 | `ramsey_non_nested_offdiag_four` | `Solution` | Comparator |
| Thm. 1.2(ii) / Thm. 4.4 | `ramsey_non_nested_offdiag_five` | `Solution` | Comparator |
| Thm. 1.2(iii) / Cor. 4.5 | `ramsey_non_nested_offdiag_le_five` | `Solution` | Comparator |
| Thm. 1.3(i) / Cor. 4.7(i) | `hasMonoNonNestedMatching_four_mul_sub_six` | `Solution` | Comparator |
| Thm. 1.3(ii) / Cor. 4.7(ii) | `ramsey_non_nested_bounds` | `Solution` | Comparator |
| Thm. 1.4 / Thm. 5.3 | `polarized_safe_horizon_obstruction` (2(a + b) ≤ S.card; corollary in prose) | `Obstruction` | Lean + prose |
| Lem. 2.2, Prop. 2.3 | `isNonNestedMatching_iff_right_strictMono`, `card_and_isNonNestedMatching_iff_exists_strictMono` | `Foundations` | Lean export |
| Lem. 2.4, Prop. 2.5 | `image_strictMono`, `image_revEdge`, `not_hasNonNestedRamsey_of_lt` | `Foundations`, `Lifting` | Lean export |
| Lem. 3.2, Lem. 3.3 | `safe_subset_reduction`, `isSafeEdge_singleHolePrefix` | `Lifting` | Lean export |
| Prop. 3.4, Lem. 3.5 | `verifyCertTree_sound`, `safe3_force_left`, `hasMonoNonNestedMatching_five_of_offdiag34` | `CertEngine`, `SmallCerts` | Lean export |
| Lem. 4.1, Prop. 4.2 | `k4_has_true_reduces`, `hasNonNestedRamsey_one/two/three`, `hasMonoNonNestedMatching_five` | `OffDiagonal` | Lean export |
| Thm. 4.6, Lem. 5.2 | `hasNonNestedRamsey_of_row`, `isSafeEdge_polar_blocks` | `Lifting`, `Obstruction` | Lean export |
| Rem. 5.4 | Companion degree/clique arguments and finite checks (n ≤ 5, K₁₁ in `--selfcheck`; n = 6, 7 via `--polar-n67`) | `verify/*.py` | Informal |

### 6.2. Formal Coverage and Audit Locks

Table 3 distinguishes three verification tiers: (i) the six headline Ramsey declarations in `Solution.lean` selected and audited against `Challenge.lean` by `comparator.json`; (ii) unselected Lean 4 exports in `NonNestedMatching/*.lean` establishing the supporting structural lemmas, the general row-r lifting theorem, and the inequality 2(|M_R| + |M_B|) ≤ |S| of `polarized_safe_horizon_obstruction`; and (iii) prose consequences and informal companion remarks not exported as separate Lean theorems, specifically the non-empty decrement consequence |S| > min(2a + b, a + 2b) in Theorems 1.4 and 5.3 (deduced in prose from 2(a + b) ≤ |S| for |S| ≥ 1) and Remark 5.4. In addition, `Audit.lean` imports `Solution` and verifies all five unit tests from upstream `NonNestedMatching.lean`, upper-triangular colouring invariance, concrete instantiations (R*(4, 6) = 15, R*(5, 6) = 16, R_nn(6) ≤ 18, R_nn(7) ≤ 22), and `#print axioms` across all six comparator theorems and `polarized_safe_horizon_obstruction`. Both `Challenge` and `Solution` were replayed through `leanchecker` (including `leanchecker --fresh Solution`).

---

## 7. Computational Methods and Reproducibility

The finite decision trees in `NonNestedMatching/CertData.lean` (Table 1) were constructed via counterexample-guided abstraction refinement (CEGAR) and dynamic-programming tree compaction over extracted unsatisfiable cores (without claiming global leaf-count minimality); restricting to pure matching leaves (630 leaves and 1,259 nodes for (14, 5) with opposite-colour endpoints) required zero auxiliary safe-cut glue lemmas, while chunking declarations to at most 3 nested `branch` constructors each (with `leaf` nodes permitted below those three branches, leaving Table 1's full tree depths unchanged) kept each per-tree kernel `decide` reduction under 0.5 seconds on the reference test machine (Windows 11 x86_64, Lean `v4.36.0`).

To provide an independent check outside Lean, `verify/verify_nonnested_ramsey.py` (using only the Python 3 standard library and `verify/certificates.json`) recomputes from scratch:
1. equivalence of four definitions of non-nested matchings (`Challenge.IsNonNestedMatching`, sorted-endpoint monotonicity, 1221-pattern avoidance, and FIFO 1-queue sweep) across 85,153 predicate comparisons over four enumerated input passes with overlaps (exhaustive over all 2^(m²) subsets of Fin m × Fin m for m ≤ 4 [66,067], exhaustive over all 2^C(m, 2) upper-triangular subsets for m ≤ 5 [1,100, giving Motzkin counts 1, 1, 2, 4, 9, 21], size-≤ 3 subsets on m = 5 [2,626], and 15 × 2¹⁰ single-invalid-pair augmentations on m = 5 [15,360]; 0 mismatches);
2. 336 Cockayne–Lorimer lower-bound triples (77 diagonal); 7 separate JSON decision trees in `certificates.json` (validated by a JSON leaf/path soundness model that also checks topological indexing and branch non-redundancy, covering the five `CertData.lean` trees of Table 1 plus JSON-only (2, 1) [1 leaf] and (11, 4) Variant B [64 leaves]); all 1,024 K₄ boundary configurations (2¹⁰); both a 9-rule ≤ 1-hole prefix grouping of all 2²¹ = 2,097,152 K₇ colourings (31 × 2¹⁶ non-all-red five-edge boundary cases plus 65,536 all-red extensions) and direct replay of Table 2's 5-cross-edge 9-branch tree across all 2¹⁵ = 32,768 residual K₇ colourings (0 uncovered); 1,600 row-lifting pairs; and G_polar(n) invariants (n = 3..6), degree/prefix checks (n = 3..7), exact least thresholds (n = 3, 4, 5 in `--selfcheck`, and n = 6, 7 via `--polar-n67`), and all 1,969 subsets 3 ≤ |S| ≤ 9 on the 8-blue-edge K₁₁ colouring;
3. 6 injected negative controls (corrupted leaf matchings, unfixed leaf edges, sub-threshold m = 3n − 2, and horizon breaches on G_polar(3)), all rejected (measured at ≈ 1.6 seconds on Windows 11 x86_64, CPython 3.14).

Anyone can reproduce the Lean build, kernel replay, and standalone verifier from the repository root with:

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
lake env leanchecker --fresh Solution
python verify/verify_nonnested_ramsey.py --selfcheck
python verify/verify_nonnested_ramsey.py --polar-n67
```

---

## 8. Related Work and Status of the Problem

**Originating conjectures and catalogue status.** Barát, Gyárfás, and Tóth [3] posed Conjecture 2.5 (R_nn(n) = 3n − 1) and multicolour Conjecture 2.8 (specializing at t = 2 colours to R*(k, n) = 2n + k − 1 for 1 ≤ k ≤ n), proving R*(2, n) = 2n + 1 (n ≥ 2), R*(3, n) = 2n + 2 (n ≥ 3), and R_nn(n) ≤ 4n − 3 (n ≥ 2) via convex crossing matchings (whose extremal colourings on K_{4r} were recently characterized in Lean 4 by Fernández-Burló [7]). Barát [1] proposed the diagonal question as Problem 1.1 in Onderko's collection of open problems from the 33rd Workshop on Cycles and Colourings (stating the elementary bounds 3n − 1 ≤ R_nn(n) ≤ 4n − 2, describing an informal improvement by a small constant, and reporting small-case checks through n = 5 or 6). On December 12, 2026, `FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean` was merged into `google-deepmind/formal-conjectures` [8] via Pull Request `#9433` (closing Issue `#9430`, file commit `a8dbfb69c8c69d5a7a776872f1b6d058790de5a6`, pinned repository commit `e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`), formalizing the shared predicates, proving n = 1 (`three_mul_sub_one_one`), and recording `ramsey_non_nested` and `three_mul_sub_one` as open research problems.

**Unpublished 4n − 6 bound and single-colour Turán developments.** In [2, Section 3.2, pp. 14–15], Barát, Freschi, and Tóth reported as secondary source an unpublished personal communication [9] (Ref. [12], p. 18) of Frankl, Kovács, Ködmön, Szabó, and Zólomy improving the constant 3 in 4n − 3 to 6, without a published proof or an explicit n-range in the displayed bound (because 4·4 − 6 = 10 < 11 = R_nn(4), n ≥ 5 is the applicable domain); audited public repositories and institutional archives through December 13, 2026 contain no preprint or published proof of [9], so Theorem 1.3(i) independently proves and formalizes R_nn(n) ≤ 4n − 6 (n ≥ 5) via row-5 lifting without claiming priority over that announcement. Barát, Freschi, and Tóth also posed single-colour Turán Conjecture 2.6 (ex_<(m, ¬Nest-M_k) = (k − 1)m for m ≥ 2k) and showed conditionally in [2, Lemma 3.3, p. 15] that it would imply R_nn(n) ≤ (2 + √3)n. Subsequently, Jandhyala [11] proved the plain Turán bound for k = 3, 4 and refuted its strong form at k = 4, Geng [10] gave a separate Lean 4 proof for k = 3, and de Castro [5] disproved plain Conjecture 2.6 for every k ≥ 5, establishing positive excess ≥ (k − 1)m + 1 for all m ≥ 2k + 1 [5, Proposition 4.2] and quadratic excess Θ(k²) for m ≥ 2k + 2⌊(k + 1)/3⌋ − 3 [5, Theorem 4.5 and Corollary 4.8], closing off the direct hypothesis of [2, Lemma 3.3]. Separately, Zheng [16] studied supersaturation and Ramsey multiplicity for n = 2, while de Castro [6] (formalized in `lefttosolve2/open-math-agents` [13]) disproved the 3-colour generalization [3, Conjecture 4.1(i)] on K₁₀, leaving the 2-colour problems unaffected.

**External finite computations and audit scope boundary.** External computational repositories checked R_nn(n) = 3n − 1 for 4 ≤ n ≤ 7 via CaDiCaL/Kissat with DRAT certificates in `TRBF/kogaion` [12] (leaving n ≥ 8 open and Lean 4 unattempted), checked 12 finite (k, ℓ) pairs total (3 diagonal for n = 4, 5, 6 and 9 strictly off-diagonal) via PySAT/MiniSat in [15] (unformalized), and recorded a C# DPLL lower-bound colouring witness at (n, m) = (6, 16) without an n = 6 upper-bound output in [14]. Thus R_nn(n) = 3n − 1 is externally SAT/DRAT-checked for n = 6, 7 by Kogaion [12] outside this Lean package's exact diagonal range 1 ≤ n ≤ 5 (building on the n = 1 theorem in upstream [8]), while n ≥ 8 remains open. Across public indexed sources audited on December 13, 2026 (including the Palomar Formalization Registry, `google-deepmind/formal-conjectures`, arXiv, Zenodo, DataCite, Crossref, Semantic Scholar, and GitHub, with zero matching Palomar entries found for this problem), we found no prior proof of the two-colour infinite families R*(4, n) = 2n + 3 (n ≥ 4) or R*(5, n) = 2n + 4 (n ≥ 5), no published proof of R_nn(n) ≤ 4n − 6 (n ≥ 5), and no prior Lean 4 proofs of 2 ≤ n ≤ 5, R*(4, n), R*(5, n), or R_nn(n) ≤ 4n − 6; coverage across private, unindexed, anti-bot-gated, unpublished [9], or concurrent work is undetermined, and no priority claim is made.

---

## 9. Conclusion and Open Problems

By combining single-hole safe-prefix reductions on K₄ and K₇ with reflective kernel decision trees, we resolved the k = 4 and k = 5 two-colour infinite rows of Conjecture 2.8 of Barát, Gyárfás, and Tóth [3] and lifted row r = 5 to R_nn(n) ≤ 4n − 6 for all n ≥ 5, while Theorem 1.4 shows that on G_polar(n) (n ≥ 3), no non-empty subset |S| ≤ n − 2 satisfies |S| ≤ min(2a + b, a + 2b) under colour-independent `IsSafeEdge` (excluding a universal initial step of that specific kind at fixed horizon H via n ≥ H + 2, without ruling out colour-dependent or structure-inspecting arguments). Two concrete open directions stand out:
1. *Full diagonal conjecture:* Formalize R_nn(n) = 3n − 1 for n = 6, 7 in Lean (certified externally via SAT/DRAT in [12]), and prove or disprove R_nn(n) = 3n − 1 for n ≥ 8.
2. *Higher off-diagonal rows and sub-4n asymptotics:* Establish R*(k, n) = 2n + k − 1 for k ≥ 6 (each row r automatically yields R_nn(n) ≤ 4n − (r + 1) for n ≥ r by Theorem 4.6), or prove R_nn(n) ≤ (4 − ε)n + O(1) for some constant ε > 0. Note that an unconditional single-colour Turán upper bound ex_<(m, ¬Nest-M_k) ≤ (k − 1)m + c k² + O(k) with c < 1/4 (between de Castro's 1/18 lower bound [5] and [2, Theorem 2.5]'s 1/2 upper bound) would imply R_nn(n) ≤ (2 + √(3 + 4c))n + O(1) < 4n.

---

## Acknowledgements

The author thanks the Mathlib community and the contributors to `google-deepmind/formal-conjectures` for `NonNestedMatching.lean`, as well as János Barát, András Gyárfás, Andrea Freschi, Géza Tóth, E. J. Cockayne, P. J. Lorimer, Nóra Frankl, Benedek Kovács, Lili Ködmön, Barnabás Szabó, and Kristóf Zólomy for foundational work on ordered and striped matching Ramsey numbers.

---

## 10. Disclosure of AI Assistance

This research was conducted by Lucas Flowers (human author, research lead, and responsible maintainer). Under the author's direction, `gemini-4-carbon` (Google DeepMind, accessed via T3 Code's emulated Antigravity driver) carried out candidate problem screening, CEGAR and dynamic programming certificate generation, mathematical proof construction for the K₄/K₇ prefix cascades, row-lifting principle, and G_polar(n) safe-edge bound, Lean 4 (`v4.36.0`) formalization, standalone Python verification, and manuscript/package drafting; `gemini-4-neon` (Google DeepMind) executed separate read-only prior-art and fallback editorial review audits; and `gpt-6.2-sol` (OpenAI Codex CLI) executed read-only pre-submission editorial review. No AI system is listed as an author, and the human author takes sole responsibility for the mathematical accuracy, formalization fidelity, citations, and public claims of this work.

---

## Code and Data Availability

The complete Lean 4 formalization (`Challenge.lean`, `Solution.lean`, `NonNestedMatching/*.lean`, and `Audit.lean`), `comparator.json`, `formalization.yaml`, standalone pure-Python verifier (`verify/verify_nonnested_ramsey.py` and `verify/certificates.json`), and LaTeX source of this manuscript are included in this submission snapshot under the Apache 2.0 license.

---

## References

1. J. Barát, *Non-nested matching* (Problem 1.1), in A. Onderko (ed.), *Open problems of the 33rd Workshop on Cycles and Colourings*, author-posted preprint (2025), p. 2. <https://arxiv.org/abs/2511.02892v1>
2. J. Barát, A. Freschi, and G. Tóth, *Matchings avoiding ordered patterns*, author-posted preprint (2025), 19 pp. (Section 3.2, pp. 14–15, and Ref. [12], p. 18). <https://arxiv.org/abs/2512.15461v2>
3. J. Barát, A. Gyárfás, and G. Tóth, *Monochromatic spanning trees and matchings in ordered complete graphs*, J. Graph Theory **105** (2024), no. 4, 523–541 (author-posted preprint <https://arxiv.org/abs/2210.10135v2>). <https://doi.org/10.1002/jgt.23058>
4. E. J. Cockayne and P. J. Lorimer, *The Ramsey number for stripes*, J. Austral. Math. Soc. **19** (1975), no. 2, 252–256. <https://doi.org/10.1017/S1446788700029554>
5. P. M. M. de Castro, *Minimum blockers and extremal graphs for nonnested matchings*, author-posted preprint (2026), 30 pp. <https://arxiv.org/abs/2609.14484v2>
6. P. M. M. de Castro, *Counterexamples to the multicolor nonnested matching conjecture*, Hexagon Math preprint `2610.00329v1` (2026). <https://hexagonmath.org/2610.00329v1>
7. A. Fernández-Burló, *The extremal 2-colourings for monochromatic crossing matchings in convex position*, Zenodo preprint (2026), 9 pp. <https://doi.org/10.5281/zenodo.24636383>
8. The Formal Conjectures Authors, *`FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean`*, in `google-deepmind/formal-conjectures`, commit `e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322` (PR `#9433`, Dec. 12, 2026). <https://github.com/google-deepmind/formal-conjectures/blob/e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322/FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean>
9. N. Frankl, B. Kovács, L. Ködmön, B. Szabó, and K. Zólomy, personal communication improving the constant in 4n − 3 to 6, reported as Ref. [12] (p. 18) in [2, Section 3.2, pp. 14–15].
10. Q. Geng, *A Vertex-Merging Proof of the Non-Nested Three-Matching Bound in Lean 4*, Zenodo archive and GitHub repository `Eichlier/nonnested-matchings-lean` (Dec. 13, 2026). <https://doi.org/10.5281/zenodo.25146202>
11. V. Jandhyala, *Non-nested matchings in ordered graphs: the cases k = 3 and k = 4*, Zenodo preprint (Nov. 26, 2026), 12 pp. <https://doi.org/10.5281/zenodo.24547648>
12. Open Problems Hunter (Kogaion Lab), *Barát non-nested matching ordered Ramsey (n = 4..7 SAT/DRAT verification report)*, in `TRBF/kogaion`, commit `4f3d3f8624b828241d550e81f5113851ee435e55` (Nov. 27, 2026). <https://github.com/TRBF/kogaion/blob/4f3d3f8624b828241d550e81f5113851ee435e55/problems/barat-non-nested-matching-ordered-ramsey/verification.md>
13. Open Math Agents Contributors, *Lean 4 counterexample `proofs/arxiv-2210.10135.lean` to 3-colour Conjecture 4.1(i)*, in `lefttosolve2/open-math-agents`, commit `795b560460a002ed3eb54d52d8f2b88aa9af9a6a` (PR `#56611`, Nov. 29, 2026). <https://github.com/lefttosolve2/open-math-agents/blob/795b560460a002ed3eb54d52d8f2b88aa9af9a6a/proofs/arxiv-2210.10135.lean>
14. `Tomi9029`, *`MonochromaticNon-nestedMatching` (`Result`: (n, m) = (6, 16) SAT witness)*, GitHub repository, commit `b54dce5dc709d4e9a58657f831e86e713abe85a5` (Nov. 30, 2026). <https://github.com/Tomi9029/MonochromaticNon-nestedMatching/blob/b54dce5dc709d4e9a58657f831e86e713abe85a5/Result>
15. `josephcarlo102480-beep`, *Ordered non-nested matching Ramsey numbers: SAT certificates for small cases (`ARXM-30137`, `RESULTS.md`)*, commit `00c9192c7c6232f752e3037043e3825ee7ab1e7d` (submitted as PR `#2795` to `Okidoki9903/unsolved-science`, Nov. 30, 2026). <https://github.com/josephcarlo102480-beep/unsolved-science/blob/00c9192c7c6232f752e3037043e3825ee7ab1e7d/submissions/graveyard/ARXM-30137/artifacts/josephcarlo102480-beep-problem-1-1-nonnested-sat-n6/RESULTS.md>
16. H. Zheng, *Supersaturation and Ramsey multiplicity for non-nested matchings of size two*, Zenodo preprint (Dec. 13, 2026), 19 pp. <https://doi.org/10.5281/zenodo.25143853>
