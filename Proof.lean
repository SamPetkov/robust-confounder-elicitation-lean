import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation

Complete, self-contained Lean 4 formalization of
`SolveAll.RobustConfounderSelectionElicitation` matching the authoritative
SolveAll specification (`robust-confounder-selection-under-imperfect-primary-set-elicitation.md`).

## Overview of Specification & Scope
1. **Graphical Criterion:** Valid adjustment sets `A(X, Y; G)` are formalized via
   the complete graphical Generalized Adjustment Criterion (Shpitser et al. 2010;
   Perković et al. 2015/2018; van der Zander et al. 2019), equivalent to the
   distributional adjustment formula over all positive Markov-and-faithful
   distributions on `G`.
2. **Mandatory Specification Clarifications (proved necessary in Section 7):**
   - Intended soundness-and-completeness event
     `(A ≠ ∅ ∧ out ∈ some '' A) ∨ (A = ∅ ∧ out = none)` rather than the literal
     biconditional typo (Prop E1).
   - Minimal causal-direction hypothesis `Y ∉ an(X)` (Prop E2).
   - Fixed observed cardinality `n = |V| ≥ 2` (Prop E3).
   - Repaired `(X, Y)`-admissible minimal primary-set oracle forbidding only
     `de(X) ∪ de(Y)` (not `de(A) ∪ de(B)`) and retaining `{X, Y}` in the
     conditioning set (Props E4a–E4c), supporting both single-set (Interp. A)
     and family-valued (Interp. B) deterministic oracles.
3. **Zero `MeasureTheory` / Zero `Analysis.Complex`:**
   - Natural exponential `rexp` (`∑ x^k / k!`) and natural logarithm `rlog = rexp⁻¹`
     are constructed directly over `ℝ` in Section 0 (exact base `e`, satisfying
     `rlog t ≤ t - 1` for `t > 0`, `rlog (a * b) = rlog a + rlog b`, `rlog 0 = 0`).
   - Interactive bounded-budget randomized protocols and adaptive noise kernels
     are formalized exactly via finite trees and finite real sums.
-/

open scoped BigOperators
open Classical

namespace SolveAll.RobustConfounderSelectionElicitation

/-!
## Section 0: Exact Natural Exponential `rexp` and Natural Logarithm `rlog`

Constructed directly from `exp(x) = ∑_{k=0}^∞ x^k / k!` over `ℝ` using only
order completeness of `ℝ` (`sSup`), avoiding `Mathlib.Analysis.Complex`.
-/

section RealExpLog

/-- Partial sum `∑_{k < n} x^k / k!`. -/
noncomputable def expPartialSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)

lemma expPartialSum_mono {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) :
    expPartialSum x m ≤ expPartialSum x n := by
  unfold expPartialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro k _ _
  positivity

private lemma term_le_geom {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : 2 * x ≤ (N : ℝ)) :
    ∀ j : ℕ, x ^ (N + j) / ((N + j).factorial : ℝ) ≤
      (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hfact_pos : (0 : ℝ) < ((N + j).factorial : ℝ) := by positivity
    have hstep_pos : (0 : ℝ) < (N + j + 1 : ℝ) := by positivity
    have hle : x / (N + j + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hstep_pos (by norm_num : (0 : ℝ) < 2)]
      have : (N : ℝ) ≤ (N + j + 1 : ℝ) := by exact_mod_cast (by omega : N ≤ N + j + 1)
      linarith
    have hrewrite : x ^ (N + (j + 1)) / ((N + (j + 1)).factorial : ℝ) =
        (x ^ (N + j) / ((N + j).factorial : ℝ)) * (x / (N + j + 1 : ℝ)) := by
      rw [show N + (j + 1) = (N + j) + 1 by omega, pow_succ, Nat.factorial_succ]
      push_cast
      have hne1 : ((N + j).factorial : ℝ) ≠ 0 := by positivity
      have hne2 : (N + j + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrewrite, pow_succ]
    calc (x ^ (N + j) / ((N + j).factorial : ℝ)) * (x / (N + j + 1 : ℝ))
        ≤ (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) := by
          apply mul_le_mul ih hle (by positivity) (by positivity)
      _ = (x ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ)) := by ring

private lemma geom_half_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

lemma expPartialSum_bddAbove {x : ℝ} (hx : 0 ≤ x) :
    BddAbove (Set.range (expPartialSum x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * x)
  refine ⟨expPartialSum x N + 2 * (x ^ N / (N.factorial : ℝ)), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · have h1 := expPartialSum_mono hx hn
    have h2 : (0 : ℝ) ≤ 2 * (x ^ N / (N.factorial : ℝ)) := by positivity
    linarith
  · push_neg at hn
    set m := n - N
    have hnm : n = N + m := by omega
    rw [hnm]
    unfold expPartialSum
    rw [Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range m, x ^ (N + j) / ((N + j).factorial : ℝ) ≤
        2 * (x ^ N / (N.factorial : ℝ)) := by
      calc ∑ j ∈ Finset.range m, x ^ (N + j) / ((N + j).factorial : ℝ)
          ≤ ∑ j ∈ Finset.range m, (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
            apply Finset.sum_le_sum
            intro j _
            exact term_le_geom hx N hN j
        _ = (x ^ N / (N.factorial : ℝ)) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ (x ^ N / (N.factorial : ℝ)) * 2 := by
            apply mul_le_mul_of_nonneg_left (geom_half_sum_le m) (by positivity)
        _ = 2 * (x ^ N / (N.factorial : ℝ)) := by ring
    linarith

/-- Exponential for nonnegative reals: `sSup` of partial sums. -/
noncomputable def expPos (x : ℝ) : ℝ := sSup (Set.range (expPartialSum x))

lemma expPartialSum_le_expPos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    expPartialSum x n ≤ expPos x :=
  le_csSup (expPartialSum_bddAbove hx) ⟨n, rfl⟩

lemma expPos_le_iff {x M : ℝ} (hx : 0 ≤ x) :
    expPos x ≤ M ↔ ∀ n : ℕ, expPartialSum x n ≤ M := by
  constructor
  · intro h n
    exact (expPartialSum_le_expPos hx n).trans h
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact h n

lemma one_add_le_expPos {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ expPos x := by
  have h := expPartialSum_le_expPos hx 2
  unfold expPartialSum at h
  simp [Finset.sum_range_succ] at h
  linarith

lemma expPos_pos {x : ℝ} (hx : 0 ≤ x) : 0 < expPos x := by
  linarith [one_add_le_expPos hx]

lemma expPos_zero : expPos 0 = 1 := by
  apply le_antisymm
  · rw [expPos_le_iff le_rfl]
    intro n
    unfold expPartialSum
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have : ∑ k ∈ Finset.range n, (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      linarith
  · linarith [one_add_le_expPos le_rfl]

private lemma choose_div_factorial (m k : ℕ) (hk : k ≤ m) :
    ((m.choose k : ℝ) / (m.factorial : ℝ)) =
      1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hcast : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast h
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private lemma expPartialSum_add_eq (x y : ℝ) (n : ℕ) :
    expPartialSum (x + y) n =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
  unfold expPartialSum
  have hterm : ∀ m : ℕ, (x + y) ^ m / (m.factorial : ℝ) =
      ∑ k ∈ Finset.range (m + 1),
        (x ^ k / (k.factorial : ℝ)) * (y ^ (m - k) / ((m - k).factorial : ℝ)) := by
    intro m
    rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc := choose_div_factorial m k hkm
    calc x ^ k * y ^ (m - k) * (m.choose k : ℝ) * (m.factorial : ℝ)⁻¹
        = x ^ k * y ^ (m - k) * ((m.choose k : ℝ) / (m.factorial : ℝ)) := by rw [div_eq_mul_inv]; ring
      _ = x ^ k * y ^ (m - k) * (1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) := by rw [hc]
      _ = (x ^ k / (k.factorial : ℝ)) * (y ^ (m - k) / ((m - k).factorial : ℝ)) := by
          have hk1 : (k.factorial : ℝ) ≠ 0 := by positivity
          have hk2 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
          field_simp
  simp_rw [hterm]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
  · intro s hs
    have hmem := Finset.mem_sigma.mp hs
    have hm : s.1 < n := Finset.mem_range.mp hmem.1
    have hk : s.2 < s.1 + 1 := Finset.mem_range.mp hmem.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro s₁ hs₁ s₂ hs₂ h
    have hm₁ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs₁)
    have hm₂ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs₂)
    have hk₁ : s₁.2 < s₁.1 + 1 := Finset.mem_range.mp hm₁.2
    have hk₂ : s₂.2 < s₂.1 + 1 := Finset.mem_range.mp hm₂.2
    simp only [Prod.mk.injEq] at h
    rcases s₁ with ⟨a₁, b₁⟩
    rcases s₂ with ⟨a₂, b₂⟩
    dsimp at hk₁ hk₂ h ⊢
    have h1 : b₁ = b₂ := h.1
    have h2 : a₁ = a₂ := by omega
    subst h1; subst h2; rfl
  · intro p hp
    have hpf := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hsum : p.1 + p.2 < n := hpf.2
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
    · refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hsum, Finset.mem_range.mpr (by dsimp; omega)⟩)
    · simp only [add_tsub_cancel_left]
  · intro s _
    rfl

lemma expPos_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expPos (x + y) = expPos x * expPos y := by
  apply le_antisymm
  · rw [expPos_le_iff (add_nonneg hx hy)]
    intro n
    rw [expPartialSum_add_eq]
    calc ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
            (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))
        ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n,
            (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          positivity
      _ = expPartialSum x n * expPartialSum y n := by
          unfold expPartialSum
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ ≤ expPos x * expPos y := by
          apply mul_le_mul (expPartialSum_le_expPos hx n) (expPartialSum_le_expPos hy n)
            (by unfold expPartialSum; positivity) (le_of_lt (expPos_pos hx))
  · have hstep : ∀ n m : ℕ, expPartialSum x n * expPartialSum y m ≤ expPos (x + y) := by
      intro n m
      set N := max n m
      calc expPartialSum x n * expPartialSum y m
          ≤ expPartialSum x N * expPartialSum y N := by
            apply mul_le_mul (expPartialSum_mono hx (le_max_left n m))
              (expPartialSum_mono hy (le_max_right n m))
              (by unfold expPartialSum; positivity)
              (by unfold expPartialSum; positivity)
        _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
            unfold expPartialSum
            rw [Finset.sum_product, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
        _ ≤ ∑ p ∈ (Finset.range (2 * N) ×ˢ Finset.range (2 * N)).filter (fun p => p.1 + p.2 < 2 * N),
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
              omega
            · intro p _ _
              positivity
        _ = expPartialSum (x + y) (2 * N) := (expPartialSum_add_eq x y (2 * N)).symm
        _ ≤ expPos (x + y) := expPartialSum_le_expPos (add_nonneg hx hy) (2 * N)
    have hstep1 : ∀ n : ℕ, expPartialSum x n * expPos y ≤ expPos (x + y) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [expPartialSum, le_of_lt (expPos_pos (add_nonneg hx hy))]
      · have hpos' : 0 < expPartialSum x n := by
          have h1 : expPartialSum x 1 ≤ expPartialSum x n :=
            expPartialSum_mono hx (Nat.one_le_iff_ne_zero.mpr hn0)
          have h1eq : expPartialSum x 1 = 1 := by simp [expPartialSum]
          linarith
        rw [← le_div_iff₀' hpos', expPos_le_iff hy]
        intro m
        rw [le_div_iff₀' hpos']
        exact hstep n m
    have hypos := expPos_pos hy
    rw [← le_div_iff₀ hypos, expPos_le_iff hx]
    intro n
    rw [le_div_iff₀ hypos]
    exact hstep1 n

private lemma one_sub_mul_expPartialSum_le_one {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    (1 - t) * expPartialSum t n ≤ 1 := by
  cases n with
  | zero => simp [expPartialSum]
  | succ n =>
    unfold expPartialSum
    have hmul : (1 - t) * ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ) =
        ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ) -
        ∑ k ∈ Finset.range (n + 1), t ^ (k + 1) / (k.factorial : ℝ) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ']
      ring
    rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hdiff : ∑ k ∈ Finset.range n, t ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        ∑ k ∈ Finset.range n, t ^ (k + 1) / (k.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hlast : (0 : ℝ) ≤ t ^ (n + 1) / (n.factorial : ℝ) := by positivity
    linarith

lemma one_sub_mul_expPos_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * expPos t ≤ 1 := by
  have h1t : 0 < 1 - t := by linarith
  rw [← le_div_iff₀' h1t, expPos_le_iff ht0]
  intro n
  rw [le_div_iff₀' h1t]
  exact one_sub_mul_expPartialSum_le_one ht0 n

/-- Exact real natural exponential `rexp(x) = ∑_{k=0}^∞ x^k / k!`. -/
noncomputable def rexp (x : ℝ) : ℝ :=
  if 0 ≤ x then expPos x else (expPos (-x))⁻¹

lemma rexp_zero : rexp 0 = 1 := by
  simp [rexp, expPos_zero]

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  unfold rexp
  split_ifs with h
  · exact expPos_pos h
  · exact inv_pos.mpr (expPos_pos (by linarith))

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  unfold rexp
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst hx0; simp [expPos_zero]
    · have hlt : ¬ (0 ≤ -x) := by intro h; exact hx0 (by linarith)
      simp [hx, hlt]
  · have hpos : 0 ≤ -x := by linarith
    simp [hx, hpos]

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  have haux : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → rexp (a - b) = expPos a * (expPos b)⁻¹ := by
    intro a b ha hb
    by_cases h : b ≤ a
    · have hab : 0 ≤ a - b := by linarith
      rw [rexp, if_pos hab]
      have heq := expPos_add hab hb
      rw [sub_add_cancel] at heq
      have hbpos : expPos b ≠ 0 := ne_of_gt (expPos_pos hb)
      rw [heq]; field_simp
    · have hba : 0 ≤ b - a := by linarith
      have hneg : ¬ (0 ≤ a - b) := by linarith
      rw [rexp, if_neg hneg, show -(a - b) = b - a by ring]
      have heq := expPos_add hba ha
      rw [sub_add_cancel] at heq
      have hapos : expPos a ≠ 0 := ne_of_gt (expPos_pos ha)
      have hbpos : expPos b ≠ 0 := ne_of_gt (expPos_pos hb)
      have hne : expPos (b - a) ≠ 0 := ne_of_gt (expPos_pos hba)
      rw [heq]; field_simp
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [rexp, hx, hy, add_nonneg hx hy, expPos_add hx hy]
  · have := haux x (-y) hx (by linarith)
    simpa [rexp, hx, hy, sub_neg_eq_add] using this
  · have := haux y (-x) hy (by linarith)
    rw [add_comm]
    simpa [rexp, hx, hy, sub_neg_eq_add, mul_comm] using this
  · have hxy : ¬ (0 ≤ x + y) := by linarith
    have hx' : 0 ≤ -x := by linarith
    have hy' : 0 ≤ -y := by linarith
    simp only [rexp, if_neg hx, if_neg hy, if_neg hxy, show -(x + y) = -x + -y by ring,
      expPos_add hx' hy', mul_inv_rev, mul_comm]

lemma one_add_le_rexp (x : ℝ) : 1 + x ≤ rexp x := by
  by_cases hx : 0 ≤ x
  · rw [rexp, if_pos hx]
    exact one_add_le_expPos hx
  · by_cases hx1 : x ≤ -1
    · linarith [rexp_pos x]
    · rw [rexp, if_neg hx]
      have ht0 : 0 ≤ -x := by linarith
      have ht1 : -x < 1 := by linarith
      have hprod := one_sub_mul_expPos_le_one ht0 ht1
      have hpos := expPos_pos ht0
      rw [← one_div, le_div_iff₀ hpos]
      linarith

lemma rexp_strictMono : StrictMono rexp := by
  intro x y hxy
  have h1 : 1 < rexp (y - x) := by linarith [one_add_le_rexp (y - x)]
  calc rexp x = rexp x * 1 := by ring
    _ < rexp x * rexp (y - x) := mul_lt_mul_of_pos_left h1 (rexp_pos x)
    _ = rexp (x + (y - x)) := (rexp_add x (y - x)).symm
    _ = rexp y := by ring_nf

lemma rexp_le_rexp {x y : ℝ} : rexp x ≤ rexp y ↔ x ≤ y := rexp_strictMono.le_iff_le
lemma rexp_lt_rexp {x y : ℝ} : rexp x < rexp y ↔ x < y := rexp_strictMono.lt_iff_lt
lemma rexp_inj {x y : ℝ} : rexp x = rexp y ↔ x = y := rexp_strictMono.injective.eq_iff

/-- Exact real natural logarithm `rlog`, with `rlog t = 0` for `t ≤ 0`. -/
noncomputable def rlog (t : ℝ) : ℝ :=
  if 0 < t then sSup { x : ℝ | rexp x ≤ t } else 0

lemma rlog_of_nonpos {t : ℝ} (ht : t ≤ 0) : rlog t = 0 := by
  unfold rlog; rw [if_neg (by linarith)]

lemma rlog_zero : rlog 0 = 0 := rlog_of_nonpos le_rfl

private lemma exp_set_nonempty {t : ℝ} (ht : 0 < t) : { x : ℝ | rexp x ≤ t }.Nonempty := by
  refine ⟨-(1 / t), ?_⟩
  change rexp (-(1 / t)) ≤ t
  rw [rexp_neg]
  have h1 : 1 + 1 / t ≤ rexp (1 / t) := one_add_le_rexp (1 / t)
  have hpos : 0 < rexp (1 / t) := rexp_pos _
  rw [inv_le_iff_one_le_mul₀ hpos]
  have h2 : 1 ≤ t * (1 + 1 / t) := by
    have : t * (1 + 1 / t) = t + 1 := by field_simp
    linarith
  nlinarith

private lemma exp_set_bddAbove {t : ℝ} : BddAbove { x : ℝ | rexp x ≤ t } := by
  refine ⟨t - 1, ?_⟩
  intro x hx
  change rexp x ≤ t at hx
  linarith [one_add_le_rexp x]

lemma rexp_rlog {t : ℝ} (ht : 0 < t) : rexp (rlog t) = t := by
  rw [rlog, if_pos ht]
  set S := { x : ℝ | rexp x ≤ t }
  set y := sSup S
  have hne : S.Nonempty := exp_set_nonempty ht
  have hbd : BddAbove S := exp_set_bddAbove
  rcases lt_trichotomy (rexp y) t with hlt | heq | hgt
  · exfalso
    set h := (t - rexp y) / (2 * t)
    have hh0 : 0 < h := div_pos (by linarith) (by linarith)
    have hh1 : h < 1 := by
      rw [div_lt_one (by linarith)]
      linarith [rexp_pos y]
    have hbound : (1 - h) * rexp h ≤ 1 := by
      rw [rexp, if_pos (le_of_lt hh0)]
      exact one_sub_mul_expPos_le_one (le_of_lt hh0) hh1
    have h1h : 0 < 1 - h := by linarith
    have hexp_h : rexp h ≤ (1 - h)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1h]; linarith
    have hyh : rexp (y + h) ≤ t := by
      rw [rexp_add]
      calc rexp y * rexp h ≤ rexp y * (1 - h)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_h (le_of_lt (rexp_pos y))
        _ ≤ t := by
            rw [mul_inv_le_iff₀ h1h]
            have : t * (1 - h) = (t + rexp y) / 2 := by
              dsimp [h]; field_simp; ring
            linarith
    have hmem : y + h ∈ S := hyh
    have hle : y + h ≤ y := le_csSup hbd hmem
    linarith
  · exact heq
  · exfalso
    set h := (rexp y - t) / (2 * rexp y)
    have hypos : 0 < rexp y := rexp_pos y
    have hh0 : 0 < h := div_pos (by linarith) (by linarith)
    have hh1 : h < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hbound : (1 - h) * rexp h ≤ 1 := by
      rw [rexp, if_pos (le_of_lt hh0)]
      exact one_sub_mul_expPos_le_one (le_of_lt hh0) hh1
    have h1h : 0 < 1 - h := by linarith
    have hexp_h : rexp h ≤ (1 - h)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1h]; linarith
    have hyh : t < rexp (y - h) := by
      rw [sub_eq_add_neg, rexp_add, rexp_neg]
      have hcalc : t * rexp h < rexp y := by
        calc t * rexp h ≤ t * (1 - h)⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_h (le_of_lt ht)
          _ < rexp y := by
              rw [mul_inv_lt_iff₀ h1h]
              have : rexp y * (1 - h) = (rexp y + t) / 2 := by
                dsimp [h]; field_simp; ring
              linarith
      rw [lt_mul_inv_iff₀ (rexp_pos h)]
      exact hcalc
    have hub : y ≤ y - h := by
      apply csSup_le hne
      intro x hx
      change rexp x ≤ t at hx
      exact le_of_lt (rexp_lt_rexp.mp (lt_of_le_of_lt hx hyh))
    linarith

lemma rlog_rexp (x : ℝ) : rlog (rexp x) = x :=
  rexp_inj.mp (rexp_rlog (rexp_pos x))

lemma rlog_one : rlog 1 = 0 := by
  rw [← rexp_zero, rlog_rexp]

lemma rlog_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rlog (a * b) = rlog a + rlog b := by
  apply rexp_inj.mp
  rw [rexp_rlog (mul_pos ha hb), rexp_add, rexp_rlog ha, rexp_rlog hb]

lemma rlog_inv {a : ℝ} (ha : 0 < a) : rlog a⁻¹ = -rlog a := by
  apply rexp_inj.mp
  rw [rexp_rlog (inv_pos.mpr ha), rexp_neg, rexp_rlog ha]

lemma rlog_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rlog (a / b) = rlog a - rlog b := by
  rw [div_eq_mul_inv, rlog_mul ha (inv_pos.mpr hb), rlog_inv hb, sub_eq_add_neg]

lemma rlog_pow {a : ℝ} (ha : 0 < a) (k : ℕ) : rlog (a ^ k) = (k : ℝ) * rlog a := by
  induction k with
  | zero => simp [rlog_one]
  | succ k ih =>
    rw [pow_succ, rlog_mul (pow_pos ha k) ha, ih]
    push_cast
    ring

lemma rlog_le_sub_one {t : ℝ} (ht : 0 < t) : rlog t ≤ t - 1 := by
  linarith [one_add_le_rexp (rlog t), rexp_rlog ht]

lemma rlog_lt_rlog {a b : ℝ} (ha : 0 < a) (hab : a < b) : rlog a < rlog b := by
  rw [← rexp_lt_rexp, rexp_rlog ha, rexp_rlog (lt_trans ha hab)]
  exact hab

lemma rlog_le_rlog {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rlog a ≤ rlog b := by
  rw [← rexp_le_rexp, rexp_rlog ha, rexp_rlog (lt_of_lt_of_le ha hab)]
  exact hab

lemma rlog_pos {t : ℝ} (ht : 1 < t) : 0 < rlog t := by
  rw [← rlog_one]
  exact rlog_lt_rlog zero_lt_one ht

end RealExpLog

/-!
## Section 1: Finite Causal DAG Infrastructure & Generalized Adjustment Criterion
-/

section DAGCore

/-- A finite causal DAG on `n` observed vertices (`Fin n`) and `m` latent vertices (`Fin m`),
witnessed by a strict topological ranking `topo`. -/
structure CausalDAG (n m : ℕ) where
  edge : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop
  topo : Fin n ⊕ Fin m → ℕ
  acyclic : ∀ u v, edge u v → topo u < topo v

variable {W : Type*}

/-- Directed reachability (reflexive-transitive closure). -/
abbrev Reaches (R : W → W → Prop) (u v : W) : Prop :=
  Relation.ReflTransGen R u v

/-- Undirected adjacency in `R`. -/
def Adj (R : W → W → Prop) (u v : W) : Prop :=
  R u v ∨ R v u

lemma Adj.symm {R : W → W → Prop} {u v : W} (h : Adj R u v) : Adj R v u :=
  Or.symm h

/-- Ancestors of a set `A` under relation `R` (reflexive). -/
def an (R : W → W → Prop) (A : Set W) : Set W :=
  { u | ∃ a ∈ A, Reaches R u a }

/-- Descendants of a set `A` under relation `R` (reflexive). -/
def de (R : W → W → Prop) (A : Set W) : Set W :=
  { v | ∃ a ∈ A, Reaches R a v }

lemma subset_an (R : W → W → Prop) (A : Set W) : A ⊆ an R A :=
  fun a ha => ⟨a, ha, Relation.ReflTransGen.refl⟩

lemma subset_de (R : W → W → Prop) (A : Set W) : A ⊆ de R A :=
  fun a ha => ⟨a, ha, Relation.ReflTransGen.refl⟩

lemma an_mono {R₁ R₂ : W → W → Prop} {A₁ A₂ : Set W}
    (hR : ∀ u v, R₁ u v → R₂ u v) (hA : A₁ ⊆ A₂) :
    an R₁ A₁ ⊆ an R₂ A₂ := by
  rintro u ⟨a, ha, hreach⟩
  exact ⟨a, hA ha, hreach.mono hR⟩

lemma an_trans {R : W → W → Prop} {A : Set W} {u v : W}
    (huv : Reaches R u v) (hv : v ∈ an R A) : u ∈ an R A := by
  rcases hv with ⟨a, ha, hva⟩
  exact ⟨a, ha, huv.trans hva⟩

/-- Lemma L1.1: Basic consequences of strict topological acyclicity. -/
lemma acyclic_irrefl {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) (u : W) : ¬ R u u :=
  fun h => lt_irrefl _ (hac u u h)

lemma acyclic_asymm {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} (h : R u v) : ¬ R v u :=
  fun h' => lt_asymm (hac u v h) (hac v u h')

lemma reaches_topo_le {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} (h : Reaches R u v) :
    topo u ≤ topo v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (hac _ _ hstep))

lemma reaches_topo_lt {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} (h : Reaches R u v) (hne : u ≠ v) :
    topo u < topo v := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest =>
    exact lt_of_lt_of_le (hac _ _ hstep) (reaches_topo_le hac hrest)

lemma reaches_antisymm {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W}
    (h1 : Reaches R u v) (h2 : Reaches R v u) : u = v := by
  by_contra hne
  have hlt := reaches_topo_lt hac h1 hne
  have hle := reaches_topo_le hac h2
  omega

/-- Inductive undirected walks in `R`. -/
inductive DAGWalk (R : W → W → Prop) : W → W → Type _ where
  | nil {u : W} : DAGWalk R u u
  | cons {u v w : W} (h : Adj R u v) (p : DAGWalk R v w) : DAGWalk R u w

namespace DAGWalk

def length {R : W → W → Prop} : {u v : W} → DAGWalk R u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

def support {R : W → W → Prop} : {u v : W} → DAGWalk R u v → List W
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

def IsSimple {R : W → W → Prop} {u v : W} (w : DAGWalk R u v) : Prop :=
  w.support.Nodup

def append {R : W → W → Prop} : {u v w : W} → DAGWalk R u v → DAGWalk R v w → DAGWalk R u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

def reverse {R : W → W → Prop} : {u v : W} → DAGWalk R u v → DAGWalk R v u
  | _, _, .nil => .nil
  | _, _, .cons h p => p.reverse.append (.cons h.symm .nil)

def map {R₁ R₂ : W → W → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v) :
    {u v : W} → DAGWalk R₁ u v → DAGWalk R₂ u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (h.elim (fun h1 => Or.inl (hsub _ _ h1)) (fun h2 => Or.inr (hsub _ _ h2))) (p.map hsub)

@[simp] lemma length_nil {R : W → W → Prop} {u : W} : (DAGWalk.nil (R := R) (u := u)).length = 0 := rfl
@[simp] lemma length_cons {R : W → W → Prop} {u v w : W} (h : Adj R u v) (p : DAGWalk R v w) :
    (DAGWalk.cons h p).length = p.length + 1 := rfl
@[simp] lemma length_append {R : W → W → Prop} {u v w : W} (p : DAGWalk R u v) (q : DAGWalk R v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons _ _ ih => simp [append, ih]; omega

@[simp] lemma append_nil {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

@[simp] lemma append_assoc {R : W → W → Prop} {a b c d : W}
    (p : DAGWalk R a b) (q : DAGWalk R b c) (r : DAGWalk R c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

@[simp] lemma length_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [reverse, ih]

lemma reverse_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) (q : DAGWalk R b c) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil => simp [append, reverse]
  | cons h p ih => simp [append, reverse, ih]

lemma start_mem_support {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) : u ∈ p.support := by
  cases p <;> simp [support]

lemma end_mem_support {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) : v ∈ p.support := by
  induction p with
  | nil => simp [support]
  | cons _ _ ih => simp [support, ih]

lemma mem_support_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) (q : DAGWalk R b c)
    {x : W} : x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil =>
    simp only [append, support, List.mem_singleton]
    constructor
    · intro h; exact Or.inr h
    · rintro (rfl | h); exact q.start_mem_support; exact h
  | cons _ p ih =>
    simp only [append, support, List.mem_cons, ih]
    tauto

/-- First-edge and last-edge arrow orientation predicates. -/
def StartsFwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, _, .cons (v := v) _ _ => R u v

def StartsBwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, _, .cons (v := v) _ _ => R v u

def EndsFwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, v, .cons _ .nil => R u v
  | _, _, .cons _ (.cons h r) => EndsFwd (.cons h r)

def EndsBwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, v, .cons _ .nil => R v u
  | _, _, .cons _ (.cons h r) => EndsBwd (.cons h r)

lemma startsFwd_or_bwd {R : W → W → Prop} {u v : W} :
    (w : DAGWalk R u v) → 0 < w.length → w.StartsFwd ∨ w.StartsBwd
  | .nil, h => absurd h (Nat.lt_irrefl 0)
  | .cons h _, _ => h

lemma endsFwd_or_bwd {R : W → W → Prop} {u v : W} :
    (w : DAGWalk R u v) → 0 < w.length → w.EndsFwd ∨ w.EndsBwd
  | .nil, h => absurd h (Nat.lt_irrefl 0)
  | .cons h .nil, _ => h
  | .cons _ (.cons h r), _ => endsFwd_or_bwd (.cons h r) (Nat.succ_pos _)

lemma startsFwd_append {R : W → W → Prop} {a b c : W} {p : DAGWalk R a b} (hp : 0 < p.length)
    (q : DAGWalk R b c) : (p.append q).StartsFwd ↔ p.StartsFwd := by
  cases p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons _ _ => rfl

lemma startsBwd_append {R : W → W → Prop} {a b c : W} {p : DAGWalk R a b} (hp : 0 < p.length)
    (q : DAGWalk R b c) : (p.append q).StartsBwd ↔ p.StartsBwd := by
  cases p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons _ _ => rfl

lemma endsFwd_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) {q : DAGWalk R b c}
    (hq : 0 < q.length) : (p.append q).EndsFwd ↔ q.EndsFwd := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons _ _ => rfl
    | cons _ _ => exact ih hq

lemma endsBwd_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) {q : DAGWalk R b c}
    (hq : 0 < q.length) : (p.append q).EndsBwd ↔ q.EndsBwd := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons _ _ => rfl
    | cons _ _ => exact ih hq

lemma startsBwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.StartsBwd ↔ p.EndsFwd := by
  induction p with
  | nil => simp [reverse, StartsBwd, EndsFwd]
  | cons h p ih =>
    cases p with
    | nil => simp [reverse, append, StartsBwd, EndsFwd]
    | cons h2 r =>
      have hlen : 0 < (cons h2 r).reverse.length := by simp
      rw [reverse, startsBwd_append hlen]
      exact ih

lemma startsFwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.StartsFwd ↔ p.EndsBwd := by
  induction p with
  | nil => simp [reverse, StartsFwd, EndsBwd]
  | cons h p ih =>
    cases p with
    | nil => simp [reverse, append, StartsFwd, EndsBwd]
    | cons h2 r =>
      have hlen : 0 < (cons h2 r).reverse.length := by simp
      rw [reverse, startsFwd_append hlen]
      exact ih

lemma endsFwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.EndsFwd ↔ p.StartsBwd := by
  cases p with
  | nil => simp [reverse, EndsFwd, StartsBwd]
  | cons h p =>
    rw [reverse, endsFwd_append p.reverse (q := .cons h.symm .nil) (Nat.succ_pos 0)]
    rfl

lemma endsBwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.EndsBwd ↔ p.StartsFwd := by
  cases p with
  | nil => simp [reverse, EndsBwd, StartsFwd]
  | cons h p =>
    rw [reverse, endsBwd_append p.reverse (q := .cons h.symm .nil) (Nat.succ_pos 0)]
    rfl

/-- Unified internal-vertex openness predicate on walks. -/
def IsOpenWith (R : W → W → Prop) (Coll NonColl : W → Prop) : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | u, _, .cons (v := v) _ (.cons (v := x) h₂ rest) =>
      (if R u v ∧ R x v then Coll v else NonColl v) ∧
      IsOpenWith R Coll NonColl (.cons h₂ rest)

lemma isOpenWith_mono {R : W → W → Prop} {C₁ C₂ N₁ N₂ : W → Prop}
    (hC : ∀ v, C₁ v → C₂ v) (hN : ∀ v, N₁ v → N₂ v) :
    {u v : W} → (w : DAGWalk R u v) → IsOpenWith R C₁ N₁ w → IsOpenWith R C₂ N₂ w
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | _, _, .cons (v := _) _ (.cons (v := _) h₂ rest), h =>
    ⟨by
      have hhead := h.1
      split_ifs at hhead ⊢
      · exact hC _ hhead
      · exact hN _ hhead,
     isOpenWith_mono hC hN (.cons h₂ rest) h.2⟩

lemma isOpenWith_append_iff {R : W → W → Prop} {Coll NonColl : W → Prop}
    {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    IsOpenWith R Coll NonColl (p.append q) ↔
      IsOpenWith R Coll NonColl p ∧ IsOpenWith R Coll NonColl q ∧
      (if p.EndsFwd ∧ q.StartsBwd then Coll b else NonColl b) := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons h₁ p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons h₂ r =>
        simp only [append, IsOpenWith, EndsFwd, StartsBwd, true_and]
        tauto
    | cons h₂ r =>
      have hp' : 0 < (cons h₂ r).length := Nat.succ_pos _
      simp only [append, IsOpenWith, EndsFwd]
      have hih := ih (q := q) hp' hq
      rw [append] at hih
      rw [hih]
      tauto

lemma isOpenWith_reverse_iff {R : W → W → Prop} {Coll NonColl : W → Prop}
    {u v : W} (p : DAGWalk R u v) :
    IsOpenWith R Coll NonColl p.reverse ↔ IsOpenWith R Coll NonColl p := by
  induction p with
  | nil => simp [reverse, IsOpenWith]
  | cons h p ih =>
    rename_i u₁ v₁ w₁
    cases p with
    | nil => simp [reverse, append, IsOpenWith]
    | cons h₂ r =>
      rename_i x₁
      have hp' : 0 < (cons h₂ r).reverse.length := by simp
      have h1 : 0 < (cons h.symm nil).length := Nat.succ_pos _
      rw [reverse, isOpenWith_append_iff hp' h1, ih]
      simp only [IsOpenWith, endsFwd_reverse, StartsBwd]
      by_cases h1' : R u₁ v₁ <;> by_cases h2' : R x₁ v₁ <;> simp [h1', h2'] <;> tauto

/-- Every internal vertex of `w` satisfies `P`. -/
def InternalSatisfies {R : W → W → Prop} (P : W → Prop) : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | _, _, .cons (v := v) _ (.cons h₂ rest) => P v ∧ InternalSatisfies P (.cons h₂ rest)

lemma internalSatisfies_eq_isOpenWith {R : W → W → Prop} (P : W → Prop) {u v : W}
    (w : DAGWalk R u v) :
    InternalSatisfies P w ↔ IsOpenWith R P P w := by
  induction w with
  | nil => simp [InternalSatisfies, IsOpenWith]
  | cons h p ih =>
    cases p with
    | nil => simp [InternalSatisfies, IsOpenWith]
    | cons h₂ r => simp [InternalSatisfies, IsOpenWith, ih]

lemma internalSatisfies_append_iff {R : W → W → Prop} {P : W → Prop}
    {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    InternalSatisfies P (p.append q) ↔ InternalSatisfies P p ∧ InternalSatisfies P q ∧ P b := by
  simp only [internalSatisfies_eq_isOpenWith, isOpenWith_append_iff hp hq, ite_self]

lemma internalSatisfies_reverse_iff {R : W → W → Prop} {P : W → Prop}
    {u v : W} (p : DAGWalk R u v) :
    InternalSatisfies P p.reverse ↔ InternalSatisfies P p := by
  simp only [internalSatisfies_eq_isOpenWith, isOpenWith_reverse_iff]

lemma split_at_mem_support {R : W → W → Prop} {a b x : W} (w : DAGWalk R a b)
    (hx : x ∈ w.support) :
    ∃ (p : DAGWalk R a x) (q : DAGWalk R x b), w = p.append q := by
  induction w with
  | nil =>
    simp only [support, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl⟩
  | cons h rest ih =>
    simp only [support, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨.nil, .cons h rest, rfl⟩
    · rcases ih hx' with ⟨p, q, rfl⟩
      exact ⟨.cons h p, q, rfl⟩

lemma exists_cycle_of_not_nodup {R : W → W → Prop} {a b : W} (w : DAGWalk R a b)
    (hnd : ¬ w.support.Nodup) :
    ∃ (v : W) (p : DAGWalk R a v) (q : DAGWalk R v v) (r : DAGWalk R v b),
      0 < q.length ∧ w = p.append (q.append r) := by
  induction w with
  | nil => exact absurd (List.nodup_singleton _) hnd
  | cons h rest ih =>
    rename_i u₁ v₁ w₁
    rw [support, List.nodup_cons] at hnd
    push_neg at hnd
    by_cases hmem : u₁ ∈ rest.support
    · rcases split_at_mem_support rest hmem with ⟨q₁, r, rfl⟩
      exact ⟨u₁, .nil, .cons h q₁, r, Nat.succ_pos _, rfl⟩
    · rcases ih (hnd hmem) with ⟨v, p, q, r, hq, rfl⟩
      exact ⟨v, .cons h p, q, r, hq, rfl⟩

/-- Split a walk at its FIRST internal vertex satisfying `P` (if any). -/
lemma split_first_internal {R : W → W → Prop} (P : W → Prop) {a b : W} (w : DAGWalk R a b) :
    InternalSatisfies (fun v => ¬ P v) w ∨
    ∃ (v : W) (p : DAGWalk R a v) (q : DAGWalk R v b),
      0 < p.length ∧ 0 < q.length ∧ P v ∧
      InternalSatisfies (fun x => ¬ P x) p ∧ w = p.append q := by
  induction w with
  | nil => exact Or.inl trivial
  | cons h₁ rest ih =>
    rename_i u₁ v₁ w₁
    cases rest with
    | nil => exact Or.inl trivial
    | cons h₂ r =>
      by_cases hv : P v₁
      · exact Or.inr ⟨v₁, .cons h₁ .nil, .cons h₂ r, Nat.succ_pos _, Nat.succ_pos _, hv, trivial, rfl⟩
      · rcases ih with hsat | ⟨v, p, q, hp, hq, hPv, hnp, heq⟩
        · exact Or.inl ⟨hv, hsat⟩
        · refine Or.inr ⟨v, .cons h₁ p, q, Nat.succ_pos _, hq, hPv, ?_, by rw [heq]; rfl⟩
          cases p with
          | nil => exact absurd hp (Nat.lt_irrefl 0)
          | cons _ _ => exact ⟨hv, hnp⟩

/-- Any walk with all edges forward witnesses `Reaches`. -/
def AllFwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := v) _ rest => R u v ∧ AllFwd rest

lemma allFwd_append {R : W → W → Prop} {x y z : W} {p : DAGWalk R x y} {q : DAGWalk R y z}
    (hp : AllFwd p) (hq : AllFwd q) : AllFwd (p.append q) := by
  induction p with
  | nil => exact hq
  | cons _ _ ih => exact ⟨hp.1, ih hp.2 hq⟩

lemma exists_allFwd_of_reaches {R : W → W → Prop} {a b : W} (h : Reaches R a b) :
    ∃ w : DAGWalk R a b, AllFwd w := by
  induction h with
  | refl => exact ⟨.nil, trivial⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    exact ⟨w.append (.cons (Or.inl hstep) .nil), allFwd_append hw ⟨hstep, trivial⟩⟩

lemma allFwd_reaches {R : W → W → Prop} {u v : W} {w : DAGWalk R u v} (hf : AllFwd w) :
    Reaches R u v := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons _ _ ih => exact Relation.ReflTransGen.head hf.1 (ih hf.2)

lemma allFwd_of_colliderFree_startsFwd {R : W → W → Prop} {topo : W → ℕ}
    (_hac : ∀ u v, R u v → topo u < topo v) {u v : W} {w : DAGWalk R u v}
    (hcf : IsOpenWith R (fun _ => False) (fun _ => True) w) (hs : w.StartsFwd) :
    AllFwd w := by
  induction w with
  | nil => exact absurd hs id
  | cons h₁ rest ih =>
    rename_i u₁ v₁ w₁
    cases rest with
    | nil => exact ⟨hs, trivial⟩
    | cons h₂ r =>
      rename_i x₁
      dsimp [IsOpenWith] at hcf
      have hnotcoll : ¬ (R u₁ v₁ ∧ R x₁ v₁) := by
        intro hc
        rw [if_pos hc] at hcf
        exact hcf.1
      have hnext : R v₁ x₁ := by
        rcases h₂ with hfwd | hbwd
        · exact hfwd
        · exact absurd ⟨hs, hbwd⟩ hnotcoll
      exact ⟨hs, ih hcf.2 hnext⟩

/-- Any walk starting with `→` and ending with `←` has an internal collider reachable from its start. -/
lemma exists_collider_of_startsFwd_endsBwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {Coll NonColl : W → Prop}
    {u v : W} (w : DAGWalk R u v)
    (hopen : IsOpenWith R Coll NonColl w) (hs : w.StartsFwd) (he : w.EndsBwd) :
    ∃ c, Reaches R u c ∧ Coll c := by
  induction w with
  | nil => exact absurd hs id
  | cons h₁ rest ih =>
    rename_i u₁ v₁ w₁
    cases rest with
    | nil => exact absurd he (acyclic_asymm hac hs)
    | cons h₂ r =>
      rename_i x₁
      dsimp [IsOpenWith] at hopen
      rcases h₂ with hfwd | hbwd
      · rcases ih hopen.2 hfwd he with ⟨c, hreach, hC⟩
        exact ⟨c, Relation.ReflTransGen.head hs hreach, hC⟩
      · have hc : R u₁ v₁ ∧ R x₁ v₁ := ⟨hs, hbwd⟩
        rw [if_pos hc] at hopen
        exact ⟨v₁, Relation.ReflTransGen.single hs, hopen.1⟩

/-- Directed forward walk from `a` to `b` whose vertices (except possibly `b`) avoid `Avoid`,
constructed from `Reaches R a b` via minimum-length directed path. -/
lemma exists_dir_walk_avoid_of_reaches {R : W → W → Prop} {a b : W} {P : W → Prop}
    (hreach : Reaches R a b) (hb : P b) (ha : ¬ P a) :
    ∃ (c : W) (w : DAGWalk R a c),
      0 < w.length ∧ AllFwd w ∧ P c ∧
      (∀ x ∈ w.support, x ≠ c → ¬ P x) ∧ InternalSatisfies (fun x => ¬ P x) w := by
  suffices ∀ k (a' c' : W) (w : DAGWalk R a' c'),
      w.length ≤ k → AllFwd w → P c' → ¬ P a' →
      ∃ (c : W) (w' : DAGWalk R a' c),
        0 < w'.length ∧ AllFwd w' ∧ P c ∧
        (∀ x ∈ w'.support, x ≠ c → ¬ P x) ∧ InternalSatisfies (fun x => ¬ P x) w' by
    rcases exists_allFwd_of_reaches hreach with ⟨w0, hall⟩
    exact this w0.length a b w0 le_rfl hall hb ha
  intro k
  induction k with
  | zero =>
    intro a' c' w hlen _ hc' ha'
    cases w with
    | nil => exact absurd hc' ha'
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro a' c' w hlen hall hc' ha'
    cases w with
    | nil => exact absurd hc' ha'
    | cons h₁ rest =>
      rename_i v'
      by_cases hv : P v'
      · refine ⟨v', .cons h₁ .nil, Nat.succ_pos 0, ⟨hall.1, trivial⟩, hv, ?_, trivial⟩
        intro x hx hne
        simp only [support, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx_nil
        · exact ha'
        · exact absurd rfl hne
        · cases hx_nil
      · have hlen' : rest.length ≤ k := by simp at hlen; omega
        rcases ih v' c' rest hlen' hall.2 hc' hv with ⟨c, w', hpos, hall', hPc, hsupp, hint⟩
        refine ⟨c, .cons h₁ w', Nat.succ_pos _, ⟨hall.1, hall'⟩, hPc, ?_, ?_⟩
        · intro x hx hne
          simp only [support, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ha'
          · exact hsupp x hx' hne
        · cases w' with
          | nil => exact absurd hpos (Nat.lt_irrefl 0)
          | cons _ _ => exact ⟨hv, hint⟩

lemma startsFwd_not_bwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} {w : DAGWalk R u v}
    (hsf : w.StartsFwd) : ¬ w.StartsBwd := by
  cases w with
  | nil => exact absurd hsf id
  | cons _ _ => exact acyclic_asymm hac hsf

lemma endsFwd_not_bwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} {w : DAGWalk R u v}
    (hef : w.EndsFwd) : ¬ w.EndsBwd := by
  induction w with
  | nil => exact absurd hef id
  | cons _ rest ih =>
    cases rest with
    | nil => exact acyclic_asymm hac hef
    | cons _ _ => exact ih hef

lemma allFwd_startsFwd {R : W → W → Prop} {u v : W} {w : DAGWalk R u v}
    (hl : 0 < w.length) (hf : w.AllFwd) : w.StartsFwd := by
  cases w with
  | nil => exact absurd hl (Nat.lt_irrefl 0)
  | cons _ _ => exact hf.1

lemma allFwd_endsFwd {R : W → W → Prop} {u v : W} {w : DAGWalk R u v}
    (hl : 0 < w.length) (hf : w.AllFwd) : w.EndsFwd := by
  induction w with
  | nil => exact absurd hl (Nat.lt_irrefl 0)
  | cons _ rest ih =>
    cases rest with
    | nil => exact hf.1
    | cons _ _ => exact ih (Nat.succ_pos _) hf.2

lemma allFwd_append_left {R : W → W → Prop} {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c}
    (hf : (p.append q).AllFwd) : p.AllFwd := by
  induction p with
  | nil => trivial
  | cons _ _ ih => exact ⟨hf.1, ih hf.2⟩

lemma allFwd_isOpenWith {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {C N : W → Prop} {u v : W} {w : DAGWalk R u v}
    (hf : w.AllFwd) (hi : InternalSatisfies N w) : IsOpenWith R C N w := by
  induction w with
  | nil => trivial
  | @cons u₁ v₁ _ _ rest ih =>
    cases rest with
    | nil => trivial
    | @cons _ x₁ _ _ _ =>
      dsimp [IsOpenWith]
      have hnc : ¬ (R u₁ v₁ ∧ R x₁ v₁) := fun hc => acyclic_asymm hac hf.2.1 hc.2
      rw [if_neg hnc]
      exact ⟨hi.1, ih hf.2 hi.2⟩

lemma dirOpen_no_coll_is_colliderFree {R : W → W → Prop} {C : Set W} {u v : W} {w : DAGWalk R u v}
    (ho : IsOpenWith R (fun x => x ∈ C) (fun x => x ∉ C) w)
    (hno : InternalSatisfies (fun x => x ∉ C) w) :
    IsOpenWith R (fun _ => False) (fun _ => True) w := by
  induction w with
  | nil => trivial
  | cons _ rest ih =>
    cases rest with
    | nil => trivial
    | cons _ _ =>
      dsimp [IsOpenWith] at ho ⊢
      split_ifs with hc
      · rw [if_pos hc] at ho
        exact False.elim (hno.1 ho.1)
      · exact ⟨trivial, ih ho.2 hno.2⟩

lemma map_startsBwd {R₁ R₂ : W → W → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v)
    {u v : W} {w : DAGWalk R₁ u v} (hsb : w.StartsBwd) : (w.map hsub).StartsBwd := by
  cases w with
  | nil => exact absurd hsb id
  | cons _ _ => exact hsub _ _ hsb

lemma map_endsFwd {R₁ R₂ : W → W → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v)
    {u v : W} {w : DAGWalk R₁ u v} (hef : w.EndsFwd) : (w.map hsub).EndsFwd := by
  induction w with
  | nil => exact absurd hef id
  | cons _ rest ih =>
    cases rest with
    | nil => exact hsub _ _ hef
    | cons _ _ => exact ih hef

lemma map_colliderFree_of_dirOpen {R₁ R₂ : W → W → Prop} {topo : W → ℕ}
    (hac₂ : ∀ u v, R₂ u v → topo u < topo v) (hsub : ∀ u v, R₁ u v → R₂ u v)
    {S₁ S₂ : Set W} (hS : S₁ ⊆ S₂) {u v : W} {w : DAGWalk R₁ u v}
    (ho : IsOpenWith R₁ (fun x => x ∈ S₁) (fun x => x ∉ S₁) w)
    (hno : InternalSatisfies (fun x => x ∉ S₂) w) :
    IsOpenWith R₂ (fun _ => False) (fun x => x ∉ S₂) (w.map hsub) := by
  induction w with
  | nil => trivial
  | cons h₁ rest ih =>
    rename_i u₁ v₁ _
    cases rest with
    | nil => trivial
    | cons h₂ r =>
      rename_i x₁
      dsimp [map, IsOpenWith] at ho ⊢
      have hnc₁ : ¬ (R₁ u₁ v₁ ∧ R₁ x₁ v₁) := by
        intro hc
        rw [if_pos hc] at ho
        exact hno.1 (hS ho.1)
      have hnc₂ : ¬ (R₂ u₁ v₁ ∧ R₂ x₁ v₁) := by
        intro ⟨h2a, h2b⟩
        rcases h₁ with ha1 | ha1
        · rcases h₂ with ha2 | ha2
          · exact acyclic_asymm hac₂ (hsub _ _ ha2) h2b
          · exact hnc₁ ⟨ha1, ha2⟩
        · exact acyclic_asymm hac₂ (hsub _ _ ha1) h2a
      rw [if_neg hnc₂]
      exact ⟨hno.1, ih ho.2 hno.2⟩

end DAGWalk

/-! ### Causal DAG Specific Definitions: `cn`, `forb`, `pbdRel`, `IsValidAdjSet`, `AdjustVLT`, `HasConfoundingArc`, `DistrictEdge`, `MinPrimarySets` -/

section CausalDefs

variable {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)

/-- Observed embedding into `Fin n ⊕ Fin m`. -/
abbrev obs (v : Fin n) : Fin n ⊕ Fin m := Sum.inl v

/-- Causal nodes on directed paths from `X` to `Y` (excluding `X`). -/
def cn : Set (Fin n ⊕ Fin m) :=
  { v | v ≠ Sum.inl X ∧ Reaches G.edge (Sum.inl X) v ∧ Reaches G.edge v (Sum.inl Y) }

/-- Forbidden set `de_G(cn(X, Y))`. -/
def forb : Set (Fin n ⊕ Fin m) :=
  de G.edge (cn G X Y)

/-- Proper back-door graph relation `R_pbd`: deletes outgoing edges from `X` into `cn(X, Y)`. -/
def pbdRel (u v : Fin n ⊕ Fin m) : Prop :=
  G.edge u v ∧ ¬ (u = Sum.inl X ∧ v ∈ cn G X Y)

/-- Ancestrally `C`-open walk in `R`. -/
def IsAncOpen (R : W → W → Prop) (C : Set W) {u v : W} (w : DAGWalk R u v) : Prop :=
  DAGWalk.IsOpenWith R (fun x => x ∈ an R C) (fun x => x ∉ C) w

/-- Directly (non-ancestrally) `C`-open walk in `R`. -/
def IsDirOpen (R : W → W → Prop) (C : Set W) {u v : W} (w : DAGWalk R u v) : Prop :=
  DAGWalk.IsOpenWith R (fun x => x ∈ C) (fun x => x ∉ C) w

/-- `d`-separation: no simple ancestrally `C`-open path between `a` and `b` in `R`. -/
def DSep (R : W → W → Prop) (a b : W) (C : Set W) : Prop :=
  ∀ w : DAGWalk R a b, w.IsSimple → ¬ IsAncOpen R C w

/-- Observed image of a `Finset (Fin n)` inside `Fin n ⊕ Fin m`. -/
def obsSet (S : Finset (Fin n)) : Set (Fin n ⊕ Fin m) :=
  (fun v => Sum.inl v) '' (S : Set (Fin n))

lemma mem_obsSet {S : Finset (Fin n)} {v : Fin n} :
    (Sum.inl v : Fin n ⊕ Fin m) ∈ obsSet S ↔ v ∈ S := by
  simp [obsSet]

lemma inr_not_mem_obsSet {S : Finset (Fin n)} {u : Fin m} :
    (Sum.inr u : Fin n ⊕ Fin m) ∉ obsSet S := by
  simp [obsSet]

/-- Generalized Adjustment Criterion `S ∈ A(X, Y; G)` (Shpitser et al. 2010 / Perković et al. 2018). -/
def IsValidAdjSet (S : Finset (Fin n)) : Prop :=
  X ∉ S ∧ Y ∉ S ∧
  (∀ v ∈ S, (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y) ∧
  DSep (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) (obsSet S)

/-- Observed descendants of `{X, Y}`: `F_XY(G)`. -/
noncomputable def descXY : Finset (Fin n) :=
  Finset.univ.filter (fun v => (Sum.inl v : Fin n ⊕ Fin m) ∈ de G.edge {Sum.inl X, Sum.inl Y})

lemma mem_descXY {v : Fin n} :
    v ∈ descXY G X Y ↔ Reaches G.edge (Sum.inl X) (Sum.inl v) ∨ Reaches G.edge (Sum.inl Y) (Sum.inl v) := by
  simp [descXY, de]

/-- Canonical maximal non-descendant ancestral adjustment set `Z_G = Adjust_VLT`. -/
noncomputable def AdjustVLT : Finset (Fin n) :=
  Finset.univ.filter (fun v =>
    (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} ∧
    (Sum.inl v : Fin n ⊕ Fin m) ∉ de G.edge {Sum.inl X, Sum.inl Y})

lemma mem_adjustVLT {v : Fin n} :
    v ∈ AdjustVLT G X Y ↔
      (Reaches G.edge (Sum.inl v) (Sum.inl X) ∨ Reaches G.edge (Sum.inl v) (Sum.inl Y)) ∧
      ¬ Reaches G.edge (Sum.inl X) (Sum.inl v) ∧ ¬ Reaches G.edge (Sum.inl Y) (Sum.inl v) := by
  simp [AdjustVLT, an, de, not_or]

/-- Directed path of length ≥ 1 avoiding `Avoid` on all vertices except the endpoint. -/
def DirPathAvoid (R : W → W → Prop) (Avoid : Set W) (c target : W) : Prop :=
  ∃ w : DAGWalk R c target, 0 < w.length ∧ DAGWalk.AllFwd w ∧
    c ∉ Avoid ∧ DAGWalk.InternalSatisfies (fun x => x ∉ Avoid) w

/-- Confounding arc `A ↔_G B | T`. -/
def HasConfoundingArc (A B : Fin n) (T : Finset (Fin n)) : Prop :=
  let Obs := obsSet (m := m) (insert A (insert B T))
  ∃ c : Fin n ⊕ Fin m,
    DirPathAvoid G.edge Obs c (Sum.inl A) ∧
    DirPathAvoid G.edge Obs c (Sum.inl B)

/-- District edge on `S̄ = S ∪ {X, Y}`. -/
def DistrictEdge (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  let Sbar := insert X (insert Y S)
  u ∈ Sbar ∧ v ∈ Sbar ∧ u ≠ v ∧ HasConfoundingArc G u v ((Sbar.erase u).erase v)

/-- Unordered distinct observed pair `(fst < snd)`. -/
structure Pair (n : ℕ) where
  fst : Fin n
  snd : Fin n
  hlt : fst < snd
  deriving DecidableEq

instance (n : ℕ) : Fintype (Pair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 < p.2 }
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.fst, p.snd), p.hlt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  have heq : Fintype.card (Pair n) = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card := by
    symm
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun s =>
          let h2 := (Finset.mem_powersetCard.mp s.2).2
          have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
          let a := s.1.min' hne
          let b := s.1.max' hne
          have hlt : a < b := by
            by_contra hge
            have hle : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ hne)
            have hab : a = b := le_antisymm hle (le_of_not_gt hge)
            have hsub : s.1 ⊆ {a} := by
              intro x hx
              rw [Finset.mem_singleton]
              have h1 := Finset.min'_le _ x hx
              have h2' := Finset.le_max' _ x hx
              exact le_antisymm (hab ▸ h2') h1
            have hcard := Finset.card_le_card hsub
            simp at hcard
            omega
          ⟨a, b, hlt⟩
        invFun := fun p =>
          ⟨{p.fst, p.snd}, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.hlt)⟩⟩
        left_inv := by
          intro ⟨s, hs⟩
          ext x
          have h2 := (Finset.mem_powersetCard.mp hs).2
          have hne : s.Nonempty := Finset.card_pos.mp (by omega)
          have hlt : s.min' hne < s.max' hne := by
            by_contra hge
            have hab : s.min' hne = s.max' hne :=
              le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ hne)) (le_of_not_gt hge)
            have hsub : s ⊆ {s.min' hne} := fun y hy =>
              Finset.mem_singleton.mpr (le_antisymm (hab ▸ Finset.le_max' _ y hy) (Finset.min'_le _ y hy))
            have := Finset.card_le_card hsub; simp at this; omega
          have hsub : ({s.min' hne, s.max' hne} : Finset (Fin n)) ⊆ s := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.min'_mem _ hne
            · exact Finset.max'_mem _ hne
          have hcard : ({s.min' hne, s.max' hne} : Finset (Fin n)).card = s.card := by
            rw [Finset.card_pair (ne_of_lt hlt), h2]
          have heqs := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          simp [heqs]
        right_inv := by
          intro ⟨a, b, hlt⟩
          have hne : ({a, b} : Finset (Fin n)).Nonempty := by simp
          have hmin : ({a, b} : Finset (Fin n)).min' hne = a := by
            apply le_antisymm
            · exact Finset.min'_le _ a (by simp)
            · apply Finset.le_min'; intro y hy; simp at hy; rcases hy with rfl | rfl <;> [exact le_rfl; exact le_of_lt hlt]
          have hmax : ({a, b} : Finset (Fin n)).max' hne = b := by
            apply le_antisymm
            · apply Finset.max'_le; intro y hy; simp at hy; rcases hy with rfl | rfl <;> [exact le_of_lt hlt; exact le_rfl]
            · exact Finset.le_max' _ b (by simp)
          dsimp only
          simp only [Pair.mk.injEq]
          exact ⟨hmin, hmax⟩ }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A primary-set query `(p, T)` with `p.fst ∉ T` and `p.snd ∉ T`. -/
structure Query (n : ℕ) where
  pair : Pair n
  cond : Finset (Fin n)
  hfst : pair.fst ∉ cond
  hsnd : pair.snd ∉ cond
  deriving DecidableEq

instance (n : ℕ) : Fintype (Query n) :=
  Fintype.ofEquiv { q : Pair n × Finset (Fin n) // q.1.fst ∉ q.2 ∧ q.1.snd ∉ q.2 }
    { toFun := fun q => ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
      invFun := fun q => ⟨(q.pair, q.cond), q.hfst, q.hsnd⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Repaired `(X, Y)`-admissible primary blocking set predicate (forbids ONLY `de(X) ∪ de(Y)`). -/
def IsAdmissibleBlocker (q : Query n) (C : Finset (Fin n)) : Prop :=
  Disjoint C (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY G X Y))) ∧
  ¬ HasConfoundingArc G q.pair.fst q.pair.snd (q.cond ∪ C)

/-- Family `L*(A, B; T)` of inclusion-minimal `(X, Y)`-admissible primary blocking sets. -/
noncomputable def MinPrimarySets (q : Query n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun C =>
    IsAdmissibleBlocker G X Y q C ∧
    ∀ C' : Finset (Fin n), C' ⊂ C → ¬ IsAdmissibleBlocker G X Y q C')

lemma mem_minPrimarySets {q : Query n} {C : Finset (Fin n)} :
    C ∈ MinPrimarySets G X Y q ↔
      IsAdmissibleBlocker G X Y q C ∧
      ∀ C' : Finset (Fin n), C' ⊂ C → ¬ IsAdmissibleBlocker G X Y q C' := by
  simp [MinPrimarySets]

lemma exists_minPrimary_of_admissible {q : Query n} {C₀ : Finset (Fin n)}
    (hC₀ : IsAdmissibleBlocker G X Y q C₀) :
    ∃ C ∈ MinPrimarySets G X Y q, C ⊆ C₀ := by
  -- Strong induction on `C₀.card`
  suffices ∀ k (C : Finset (Fin n)), C.card ≤ k → IsAdmissibleBlocker G X Y q C →
      ∃ C' ∈ MinPrimarySets G X Y q, C' ⊆ C from this C₀.card C₀ le_rfl hC₀
  intro k
  induction k with
  | zero =>
    intro C hcard hC
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hC0
    refine ⟨∅, (mem_minPrimarySets G X Y).mpr ⟨hC, fun C' hss => absurd hss (Finset.not_ssubset_empty C')⟩, Finset.Subset.refl _⟩
  | succ k ih =>
    intro C hcard hC
    by_cases hmin : ∀ C' : Finset (Fin n), C' ⊂ C → ¬ IsAdmissibleBlocker G X Y q C'
    · exact ⟨C, (mem_minPrimarySets G X Y).mpr ⟨hC, hmin⟩, Finset.Subset.refl _⟩
    · push_neg at hmin
      rcases hmin with ⟨C', hss, hC'⟩
      have hcard' : C'.card ≤ k := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hss) hcard)
      rcases ih C' hcard' hC' with ⟨C'', hmem'', hsub''⟩
      exact ⟨C'', hmem'', hsub''.trans hss.1⟩

/-- Lemma L1.1(4): `pbdRel` inherits strict topological acyclicity from `G`. -/
lemma pbdRel_acyclic (u v : Fin n ⊕ Fin m) (h : pbdRel G X Y u v) :
    G.topo u < G.topo v :=
  G.acyclic u v h.1

/-- Lemma L1.2: Properties of `forb` and `pbdRel`. -/
lemma forb_subset_deX : forb G X Y ⊆ de G.edge {Sum.inl X} \ {Sum.inl X} := by
  rintro v ⟨w, ⟨hwne, hXw, _⟩, hwv⟩
  refine ⟨⟨Sum.inl X, Set.mem_singleton _, hXw.trans hwv⟩, ?_⟩
  intro hvX
  rw [Set.mem_singleton_iff] at hvX
  subst hvX
  have h1 := reaches_topo_lt G.acyclic hXw (Ne.symm hwne)
  have h2 := reaches_topo_le G.acyclic hwv
  omega

lemma an_pbd_eq_an_of_disjoint_forb {C : Set (Fin n ⊕ Fin m)}
    (hdisj : ∀ c ∈ C, c ∉ forb G X Y) :
    an (pbdRel G X Y) C = an G.edge C := by
  ext u
  constructor
  · exact fun hu => an_mono (R₁ := pbdRel G X Y) (R₂ := G.edge) (fun _ _ h => h.1) subset_rfl hu
  · rintro ⟨c, hc, hreach⟩
    refine ⟨c, hc, ?_⟩
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep hrest ih =>
      rename_i a b
      apply Relation.ReflTransGen.head _ ih
      refine ⟨hstep, ?_⟩
      rintro ⟨rfl, hbcn⟩
      exact hdisj c hc ⟨b, hbcn, hrest⟩

lemma pbd_no_directed_XY (hXY : X ≠ Y) :
    ¬ Reaches (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) := by
  intro hreach
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨b, hstep, hrest⟩
  · exact hXY (Sum.inl.inj heq)
  · have hbne : b ≠ Sum.inl X := fun h => acyclic_irrefl G.acyclic (Sum.inl X) (h ▸ hstep.1)
    have hbcn : b ∈ cn G X Y :=
      ⟨hbne, Relation.ReflTransGen.single hstep.1,
        Relation.ReflTransGen.mono (fun _ _ h => h.1) hrest⟩
    exact hstep.2 ⟨rfl, hbcn⟩

/-- Lemma L1.3: Under `Y ∉ an(X)`, `AdjustVLT` equals `(an(X,Y) ∩ V) \ (forb ∪ {X,Y})`. -/
lemma adjustVLT_eq_of_no_Y_to_X (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X)) :
    ∀ v : Fin n, v ∈ AdjustVLT G X Y ↔
      v ≠ X ∧ v ≠ Y ∧
      (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} ∧
      (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y := by
  intro v
  rw [AdjustVLT, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨han, hnde⟩
    refine ⟨?_, ?_, han, ?_⟩
    · intro hvX; subst hvX; exact hnde ⟨Sum.inl v, Or.inl rfl, Relation.ReflTransGen.refl⟩
    · intro hvY; subst hvY; exact hnde ⟨Sum.inl v, Or.inr rfl, Relation.ReflTransGen.refl⟩
    · intro hforb
      rcases forb_subset_deX G X Y hforb with ⟨⟨a, ha, hav⟩, _⟩
      rw [Set.mem_singleton_iff] at ha; subst ha
      exact hnde ⟨Sum.inl X, Or.inl rfl, hav⟩
  · rintro ⟨hvX, hvY, han, hnforb⟩
    refine ⟨han, ?_⟩
    rintro ⟨b, hb, hbv⟩
    rcases han with ⟨a, ha, hva⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have := reaches_antisymm G.acyclic hva hbv; exact hvX (Sum.inl.inj this)
    · exact hnoYX (hbv.trans hva)
    · exact hnforb ⟨Sum.inl v, ⟨fun h => hvX (Sum.inl.inj h), hbv, hva⟩, Relation.ReflTransGen.refl⟩
    · have := reaches_antisymm G.acyclic hva hbv; exact hvY (Sum.inl.inj this)

/-- Lemma L1.4(1): Confounding arc symmetry. -/
lemma hasConfoundingArc_symm {A B : Fin n} {T : Finset (Fin n)} :
    HasConfoundingArc G A B T ↔ HasConfoundingArc G B A T := by
  unfold HasConfoundingArc
  have heq : insert A (insert B T) = insert B (insert A T) := Finset.insert_comm A B T
  rw [heq]
  constructor <;> rintro ⟨c, h1, h2⟩ <;> exact ⟨c, h2, h1⟩

/-- Lemma L1.4(3): Monotonicity of confounding arcs in `T`. -/
lemma hasConfoundingArc_mono {A B : Fin n} {T₁ T₂ : Finset (Fin n)} (hsub : T₁ ⊆ T₂) :
    HasConfoundingArc G A B T₂ → HasConfoundingArc G A B T₁ := by
  rintro ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
  have hobs : obsSet (m := m) (insert A (insert B T₁)) ⊆ obsSet (m := m) (insert A (insert B T₂)) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert] at hv ⊢
    rcases hv with rfl | rfl | hT
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (hsub hT))
  refine ⟨c, ⟨w₁, hl₁, hf₁, fun h => hc₁ (hobs h), ?_⟩, ⟨w₂, hl₂, hf₂, fun h => hc₂ (hobs h), ?_⟩⟩
  · rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hi₁ ⊢
    exact DAGWalk.isOpenWith_mono (fun _ hx h => hx (hobs h)) (fun _ hx h => hx (hobs h)) w₁ hi₁
  · rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hi₂ ⊢
    exact DAGWalk.isOpenWith_mono (fun _ hx h => hx (hobs h)) (fun _ hx h => hx (hobs h)) w₂ hi₂

/-- Lemma L1.4(2): Collider-free walk characterization of confounding arcs. -/
lemma hasConfoundingArc_iff_walk {A B : Fin n} {T : Finset (Fin n)} :
    HasConfoundingArc G A B T ↔
      ∃ w : DAGWalk G.edge (Sum.inl A) (Sum.inl B),
        w.StartsBwd ∧ w.EndsFwd ∧
        DAGWalk.IsOpenWith G.edge (fun _ => False) (fun x => x ∉ obsSet (insert A (insert B T))) w := by
  set Obs := obsSet (m := m) (insert A (insert B T))
  constructor
  · rintro ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
    have hcf₁ := DAGWalk.allFwd_isOpenWith G.acyclic (C := fun _ => False) hf₁ hi₁
    have hcf₂ := DAGWalk.allFwd_isOpenWith G.acyclic (C := fun _ => False) hf₂ hi₂
    refine ⟨w₁.reverse.append w₂, ?_, ?_, ?_⟩
    · rw [DAGWalk.startsBwd_append (by simpa using hl₁), DAGWalk.startsBwd_reverse]
      exact DAGWalk.allFwd_endsFwd hl₁ hf₁
    · rw [DAGWalk.endsFwd_append w₁.reverse hl₂]
      exact DAGWalk.allFwd_endsFwd hl₂ hf₂
    · rw [DAGWalk.isOpenWith_append_iff (by simpa using hl₁) hl₂]
      refine ⟨(DAGWalk.isOpenWith_reverse_iff w₁).mpr hcf₁, hcf₂, ?_⟩
      have hnb₂ : ¬ w₂.StartsBwd := DAGWalk.startsFwd_not_bwd G.acyclic (DAGWalk.allFwd_startsFwd hl₂ hf₂)
      rw [if_neg (fun h => hnb₂ h.2)]
      exact hc₁
  · rintro ⟨w, hsb, hef, hopen⟩
    suffices ∀ {u v : Fin n ⊕ Fin m} (w : DAGWalk G.edge u v),
        w.StartsBwd → w.EndsFwd →
        DAGWalk.IsOpenWith G.edge (fun _ => False) (fun x => x ∉ Obs) w →
        ∃ c, DirPathAvoid G.edge Obs c u ∧ DirPathAvoid G.edge Obs c v from
      this w hsb hef hopen
    intro u v w hsb hef hopen
    induction w with
    | nil => exact absurd hsb id
    | @cons u₁ mid _ h₁ rest ih =>
      cases rest with
      | nil => exact absurd hef (acyclic_asymm G.acyclic hsb)
      | @cons _ next _ h₂ r =>
        dsimp [DAGWalk.IsOpenWith] at hopen
        have hnc : ¬ (G.edge u₁ mid ∧ G.edge next mid) :=
          fun hc => acyclic_asymm G.acyclic hsb hc.1
        rw [if_neg hnc] at hopen
        have hmid : mid ∉ Obs := hopen.1
        rcases h₂ with hfwd | hbwd
        · have hcf_true : DAGWalk.IsOpenWith G.edge (fun _ => False) (fun _ => True) (.cons (Or.inl hfwd) r) :=
            DAGWalk.isOpenWith_mono (fun _ h => h) (fun _ _ => trivial) _ hopen.2
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd G.acyclic hcf_true hfwd
          have hint : DAGWalk.InternalSatisfies (fun x => x ∉ Obs) (.cons (Or.inl hfwd) r) := by
            rw [DAGWalk.internalSatisfies_eq_isOpenWith]
            exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h) (fun _ h => h) _ hopen.2
          exact ⟨mid,
            ⟨.cons (Or.inl hsb) .nil, Nat.succ_pos 0, ⟨hsb, trivial⟩, hmid, trivial⟩,
            ⟨.cons (Or.inl hfwd) r, Nat.succ_pos _, hall, hmid, hint⟩⟩
        · rcases ih hbwd hef hopen.2 with ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, h₂'⟩
          refine ⟨c, ⟨w₁.append (.cons (Or.inl hsb) .nil), ?_, DAGWalk.allFwd_append hf₁ ⟨hsb, trivial⟩, hc₁, ?_⟩, h₂'⟩
          · simp
          · rw [DAGWalk.internalSatisfies_append_iff hl₁ (q := .cons (Or.inl hsb) .nil) (Nat.succ_pos 0)]
            exact ⟨hi₁, trivial, hmid⟩

/-- Key branching-peak lemma: every confounding arc between `A ≠ B` has a peak `c`
with two DISTINCT children `a₁ ≠ b₁` on its directed paths to `A` and `B`. -/
lemma confoundingArc_exists_branch_peak {A B : Fin n} (hAB : A ≠ B) {T : Finset (Fin n)}
    (harc : HasConfoundingArc G A B T) :
    let Obs := obsSet (m := m) (insert A (insert B T))
    ∃ (c a₁ b₁ : Fin n ⊕ Fin m),
      c ∉ Obs ∧ G.edge c a₁ ∧ G.edge c b₁ ∧ a₁ ≠ b₁ ∧
      (a₁ = Sum.inl A ∨ DirPathAvoid G.edge Obs a₁ (Sum.inl A)) ∧
      (b₁ = Sum.inl B ∨ DirPathAvoid G.edge Obs b₁ (Sum.inl B)) := by
  set Obs := obsSet (m := m) (insert A (insert B T))
  rcases harc with ⟨c₀, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
  suffices ∀ k (c : Fin n ⊕ Fin m)
      (w₁ : DAGWalk G.edge c (Sum.inl A)) (w₂ : DAGWalk G.edge c (Sum.inl B)),
      w₁.length ≤ k → 0 < w₁.length → 0 < w₂.length →
      DAGWalk.AllFwd w₁ → DAGWalk.AllFwd w₂ →
      c ∉ Obs →
      DAGWalk.InternalSatisfies (fun x => x ∉ Obs) w₁ →
      DAGWalk.InternalSatisfies (fun x => x ∉ Obs) w₂ →
      ∃ (c' a₁ b₁ : Fin n ⊕ Fin m),
        c' ∉ Obs ∧ G.edge c' a₁ ∧ G.edge c' b₁ ∧ a₁ ≠ b₁ ∧
        (a₁ = Sum.inl A ∨ DirPathAvoid G.edge Obs a₁ (Sum.inl A)) ∧
        (b₁ = Sum.inl B ∨ DirPathAvoid G.edge Obs b₁ (Sum.inl B)) from
    this w₁.length c₀ w₁ w₂ le_rfl hl₁ hl₂ hf₁ hf₂ hc₁ hi₁ hi₂
  intro k
  induction k with
  | zero =>
    intro c w₁ _ hlen hl₁
    omega
  | succ k ih =>
    intro c w₁ w₂ hlen hl₁ hl₂ hf₁ hf₂ hc hi₁ hi₂
    cases w₁ with
    | nil => exact absurd hl₁ (Nat.lt_irrefl 0)
    | @cons _ a₁ _ _ r₁ =>
      cases w₂ with
      | nil => exact absurd hl₂ (Nat.lt_irrefl 0)
      | @cons _ b₁ _ _ r₂ =>
        by_cases hne : a₁ ≠ b₁
        · refine ⟨c, a₁, b₁, hc, hf₁.1, hf₂.1, hne, ?_, ?_⟩
          · cases r₁ with
            | nil => exact Or.inl rfl
            | cons h' r' => exact Or.inr ⟨.cons h' r', Nat.succ_pos _, hf₁.2, hi₁.1, hi₁.2⟩
          · cases r₂ with
            | nil => exact Or.inl rfl
            | cons h' r' => exact Or.inr ⟨.cons h' r', Nat.succ_pos _, hf₂.2, hi₂.1, hi₂.2⟩
        · push_neg at hne
          subst hne
          cases r₁ with
          | nil =>
            cases r₂ with
            | nil => exact absurd rfl hAB
            | cons _ _ =>
              exact absurd (mem_obsSet.mpr (Finset.mem_insert_self A _)) hi₂.1
          | cons h₁' r₁' =>
            cases r₂ with
            | nil =>
              exact absurd (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self B _))) hi₁.1
            | cons h₂' r₂' =>
              have hlen' : (DAGWalk.cons h₁' r₁').length ≤ k := by
                simp only [DAGWalk.length_cons] at hlen ⊢; omega
              exact ih a₁ (.cons h₁' r₁') (.cons h₂' r₂') hlen' (Nat.succ_pos _) (Nat.succ_pos _)
                hf₁.2 hf₂.2 hi₁.1 hi₁.2 hi₂.2

end CausalDefs
end DAGCore

/-!
## Section 2: Graphical Core & BFS-Free `O(n²)` Noiseless Closure
-/

section GraphicalClosure

variable {W : Type*}

/-- Lemma L2.1: Walk-Path d-Separation Equivalence (Guo-Zhao Lemma 2). -/
lemma walk_path_dsep_equiv {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {a b : W} (hab : a ≠ b)
    {C : Set W} (ha : a ∉ C) (hb : b ∉ C) :
    ((∃ w : DAGWalk R a b, w.IsSimple ∧ IsAncOpen R C w) ↔
     (∃ w : DAGWalk R a b, IsAncOpen R C w)) ∧
    ((∃ w : DAGWalk R a b, IsAncOpen R C w) ↔
     (∃ w : DAGWalk R a b, IsDirOpen R C w ∧ DAGWalk.InternalSatisfies (fun x => x ≠ a ∧ x ≠ b) w)) := by
  -- Part 1: `(∃ simple anc-open) ↔ (∃ anc-open)` via minimum-length deduplication
  have h1 : (∃ w : DAGWalk R a b, w.IsSimple ∧ IsAncOpen R C w) ↔
            (∃ w : DAGWalk R a b, IsAncOpen R C w) := by
    constructor
    · rintro ⟨w, _, ho⟩; exact ⟨w, ho⟩
    · rintro ⟨w₀, ho₀⟩
      suffices ∀ k (w : DAGWalk R a b), w.length ≤ k → IsAncOpen R C w →
          ∃ w' : DAGWalk R a b, w'.IsSimple ∧ IsAncOpen R C w' from
        this w₀.length w₀ le_rfl ho₀
      intro k
      induction k with
      | zero =>
        intro w hlen _
        cases w with
        | nil => exact absurd rfl hab
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro w hlen ho
        by_cases hs : w.IsSimple
        · exact ⟨w, hs, ho⟩
        · rcases DAGWalk.exists_cycle_of_not_nodup w hs with ⟨v, p, q, r, hqpos, rfl⟩
          -- Case split on whether `p = nil`, `r = nil`, or both non-nil
          cases p with
          | nil =>
            have hrlen : r.length ≤ k := by simp at hlen; omega
            have hro : IsAncOpen R C r := by
              cases r with
              | nil => exact absurd rfl hab
              | cons h₁ r₁ =>
                exact ((DAGWalk.isOpenWith_append_iff hqpos (q := .cons h₁ r₁) (Nat.succ_pos _)).mp ho).2.1
            exact ih r hrlen hro
          | cons hp₁ pr =>
            cases r with
            | nil =>
              have hplen : (DAGWalk.cons hp₁ pr).length ≤ k := by simp at hlen ⊢; omega
              have hpo : IsAncOpen R C (.cons hp₁ pr) := by
                rw [DAGWalk.append_nil] at ho
                exact ((DAGWalk.isOpenWith_append_iff (p := .cons hp₁ pr) (Nat.succ_pos _) hqpos).mp ho).1
              exact ih (.cons hp₁ pr) hplen hpo
            | cons hr₁ rr =>
              set p' := DAGWalk.cons hp₁ pr
              set r' := DAGWalk.cons hr₁ rr
              have hpp : 0 < p'.length := Nat.succ_pos _
              have hrp : 0 < r'.length := Nat.succ_pos _
              have hqrp : 0 < (q.append r').length := by simp; omega
              have h1' := (DAGWalk.isOpenWith_append_iff hpp hqrp).mp ho
              have h2' := (DAGWalk.isOpenWith_append_iff hqpos hrp).mp h1'.2.1
              have hopen_pr : IsAncOpen R C (p'.append r') := by
                rw [IsAncOpen, DAGWalk.isOpenWith_append_iff hpp hrp]
                refine ⟨h1'.1, h2'.2.1, ?_⟩
                split_ifs with hcoll
                · -- `v` is a collider in `p'.append r'`: `p'.EndsFwd ∧ r'.StartsBwd`
                  rcases DAGWalk.startsFwd_or_bwd q hqpos with hqf | hqb
                  · rcases DAGWalk.endsFwd_or_bwd q hqpos with hqef | hqeb
                    · -- Subcase A2: `q.EndsFwd ∧ r'.StartsBwd` → `v` collider at `q|r'`
                      have hcond := h2'.2.2
                      rw [if_pos ⟨hqef, hcoll.2⟩] at hcond
                      exact hcond
                    · -- Subcase A3: `q.StartsFwd ∧ q.EndsBwd` → internal collider in `q`
                      rcases DAGWalk.exists_collider_of_startsFwd_endsBwd hac q h2'.1 hqf hqeb with
                        ⟨c, hvc, hc_an⟩
                      exact an_trans hvc hc_an
                  · -- Subcase A1: `p'.EndsFwd ∧ q.StartsBwd` → `v` collider at `p'|q`
                    have hcond := h1'.2.2
                    rw [DAGWalk.startsBwd_append hqpos, if_pos ⟨hcoll.1, hqb⟩] at hcond
                    exact hcond
                · -- `v` is a non-collider in `p'.append r'`: `¬ p'.EndsFwd ∨ ¬ r'.StartsBwd`
                  have hor : ¬ p'.EndsFwd ∨ ¬ r'.StartsBwd := not_and_or.mp hcoll
                  rcases hor with hnpf | hnrb
                  · have hcond := h1'.2.2
                    rw [if_neg (fun h => hnpf h.1)] at hcond
                    exact hcond
                  · have hcond := h2'.2.2
                    rw [if_neg (fun h => hnrb h.2)] at hcond
                    exact hcond
              have hlen_pr : (p'.append r').length ≤ k := by simp at hlen ⊢; omega
              exact ih (p'.append r') hlen_pr hopen_pr
  -- Part 2: `(∃ anc-open) ↔ (∃ dir-open avoiding {a, b} internally)`
  have h2 : (∃ w : DAGWalk R a b, IsAncOpen R C w) ↔
            (∃ w : DAGWalk R a b, IsDirOpen R C w ∧ DAGWalk.InternalSatisfies (fun x => x ≠ a ∧ x ≠ b) w) := by
    constructor
    · -- `(⇒)`: first expand colliders outside `C` into detours, then trim endpoints by min length
      rintro ⟨w₀, ho₀⟩
      -- Step 2a: expand any ancestrally open walk into a directly open walk preserving first/last orientation
      have hexpand : ∀ {u v : W} (w : DAGWalk R u v), 0 < w.length → IsAncOpen R C w →
          ∃ w' : DAGWalk R u v, 0 < w'.length ∧ IsDirOpen R C w' ∧
            (w'.StartsFwd ↔ w.StartsFwd) ∧ (w'.StartsBwd ↔ w.StartsBwd) ∧
            (w'.EndsFwd ↔ w.EndsFwd) ∧ (w'.EndsBwd ↔ w.EndsBwd) := by
        intro u v w
        induction w with
        | nil => intro hl; exact absurd hl (Nat.lt_irrefl 0)
        | @cons u₁ mid _ h₁ rest ih =>
          intro _ ho
          cases rest with
          | nil =>
            exact ⟨.cons h₁ .nil, Nat.succ_pos 0, trivial, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
          | @cons _ next _ h₂ r =>
            dsimp [IsAncOpen, DAGWalk.IsOpenWith] at ho
            rcases ih (Nat.succ_pos _) ho.2 with ⟨w', hw'p, hw'o, hsf, hsb, hef, heb⟩
            by_cases hcoll : R u₁ mid ∧ R next mid
            · rw [if_pos hcoll] at ho
              by_cases hmidC : mid ∈ C
              · refine ⟨.cons h₁ w', Nat.succ_pos _, ?_, Iff.rfl, Iff.rfl, ?_, ?_⟩
                · rw [IsDirOpen, show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                      DAGWalk.isOpenWith_append_iff (p := .cons h₁ .nil) (Nat.succ_pos 0) hw'p]
                  refine ⟨trivial, hw'o, ?_⟩
                  rw [if_pos ⟨hcoll.1, hsb.mpr hcoll.2⟩]
                  exact hmidC
                · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                      DAGWalk.endsFwd_append _ hw'p]
                  exact hef
                · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                      DAGWalk.endsBwd_append _ hw'p]
                  exact heb
              · rcases ho.1 with ⟨c₀, hc₀, hreach⟩
                rcases DAGWalk.exists_dir_walk_avoid_of_reaches hreach hc₀ hmidC with
                  ⟨c, d, hdp, hdfwd, hcC, _, hdint⟩
                have hdopen : IsDirOpen R C d := DAGWalk.allFwd_isOpenWith hac hdfwd hdint
                have hdsf : d.StartsFwd := DAGWalk.allFwd_startsFwd hdp hdfwd
                have hdef : d.EndsFwd := DAGWalk.allFwd_endsFwd hdp hdfwd
                have hd_rev_p : 0 < d.reverse.length := by simpa using hdp
                have hdet_open : IsDirOpen R C (d.append d.reverse) := by
                  rw [IsDirOpen, DAGWalk.isOpenWith_append_iff hdp hd_rev_p]
                  refine ⟨hdopen, (DAGWalk.isOpenWith_reverse_iff d).mpr hdopen, ?_⟩
                  rw [if_pos ⟨hdef, (DAGWalk.startsBwd_reverse d).mpr hdef⟩]
                  exact hcC
                have hdet_p : 0 < (d.append d.reverse).length := by simp; omega
                have hdet_w'_open : IsDirOpen R C ((d.append d.reverse).append w') := by
                  rw [IsDirOpen, DAGWalk.isOpenWith_append_iff hdet_p hw'p]
                  refine ⟨hdet_open, hw'o, ?_⟩
                  have hnb : ¬ (d.append d.reverse).EndsFwd := by
                    rw [DAGWalk.endsFwd_append d hd_rev_p, DAGWalk.endsFwd_reverse]
                    exact DAGWalk.startsFwd_not_bwd hac hdsf
                  rw [if_neg (fun h => hnb h.1)]
                  exact hmidC
                have hfull_open : IsDirOpen R C ((DAGWalk.cons h₁ .nil).append ((d.append d.reverse).append w')) := by
                  rw [IsDirOpen, DAGWalk.isOpenWith_append_iff (p := .cons h₁ .nil) (Nat.succ_pos 0) (by simp; omega)]
                  refine ⟨trivial, hdet_w'_open, ?_⟩
                  have hnb : ¬ ((d.append d.reverse).append w').StartsBwd := by
                    rw [DAGWalk.startsBwd_append hdet_p, DAGWalk.startsBwd_append hdp]
                    exact DAGWalk.startsFwd_not_bwd hac hdsf
                  rw [if_neg (fun h => hnb h.2)]
                  exact hmidC
                refine ⟨(DAGWalk.cons h₁ .nil).append ((d.append d.reverse).append w'),
                  by simp only [DAGWalk.length_append, DAGWalk.length_cons, DAGWalk.length_nil]; omega,
                  hfull_open, Iff.rfl, Iff.rfl, ?_, ?_⟩
                · rw [DAGWalk.endsFwd_append _ (by simp; omega), DAGWalk.endsFwd_append _ hw'p]
                  exact hef
                · rw [DAGWalk.endsBwd_append _ (by simp; omega), DAGWalk.endsBwd_append _ hw'p]
                  exact heb
            · rw [if_neg hcoll] at ho
              refine ⟨.cons h₁ w', Nat.succ_pos _, ?_, Iff.rfl, Iff.rfl, ?_, ?_⟩
              · rw [IsDirOpen, show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                    DAGWalk.isOpenWith_append_iff (p := .cons h₁ .nil) (Nat.succ_pos 0) hw'p]
                have hnc' : ¬ (R u₁ mid ∧ w'.StartsBwd) := fun h => hcoll ⟨h.1, hsb.mp h.2⟩
                refine ⟨trivial, hw'o, ?_⟩
                dsimp [DAGWalk.EndsFwd]
                rw [if_neg hnc']
                exact ho.1
              · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                    DAGWalk.endsFwd_append _ hw'p]
                exact hef
              · rw [show DAGWalk.cons h₁ w' = (DAGWalk.cons h₁ .nil).append w' from rfl,
                    DAGWalk.endsBwd_append _ hw'p]
                exact heb
      have hw₀p : 0 < w₀.length := by
        cases w₀ with
        | nil => exact absurd rfl hab
        | cons _ _ => exact Nat.succ_pos _
      rcases hexpand w₀ hw₀p ho₀ with ⟨w₁, _, ho₁, _, _, _, _⟩
      -- Step 2b: trim internal occurrences of `a` or `b` by induction on length
      suffices ∀ k (w : DAGWalk R a b), w.length ≤ k → IsDirOpen R C w →
          ∃ w' : DAGWalk R a b, IsDirOpen R C w' ∧ DAGWalk.InternalSatisfies (fun x => x ≠ a ∧ x ≠ b) w' from
        this w₁.length w₁ le_rfl ho₁
      intro k
      induction k with
      | zero =>
        intro w hlen _
        cases w with
        | nil => exact absurd rfl hab
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro w hlen ho
        rcases DAGWalk.split_first_internal (fun x => x = a ∨ x = b) w with hsat | ⟨v, p, q, hp, hq, hv, _, rfl⟩
        · refine ⟨w, ho, ?_⟩
          rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hsat ⊢
          exact DAGWalk.isOpenWith_mono (fun _ h => not_or.mp h) (fun _ h => not_or.mp h) w hsat
        · have hopen := (DAGWalk.isOpenWith_append_iff hp hq).mp ho
          rcases hv with rfl | rfl
          · have hqlen : q.length ≤ k := by simp at hlen; omega
            exact ih q hqlen hopen.2.1
          · have hplen : p.length ≤ k := by simp at hlen; omega
            exact ih p hplen hopen.1
    · rintro ⟨w, hdir, _⟩
      exact ⟨w, DAGWalk.isOpenWith_mono (fun _ hx => subset_an R C hx) (fun _ hx => hx) w hdir⟩
  exact ⟨h1, h2⟩

/-- Lemma L2.2: Symmetric District Criterion under `Y ∉ an(X)`. -/
lemma district_criterion {n m : ℕ} (G : CausalDAG n m) {X Y : Fin n} (hXY : X ≠ Y)
    (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X))
    {S : Finset (Fin n)} (hS : ∀ v ∈ S, v ∉ descXY G X Y) :
    IsValidAdjSet G X Y S ↔ ¬ Reaches (DistrictEdge G X Y S) X Y := by
  have hXS : X ∉ S := fun h => hS X h ((mem_descXY G X Y).mpr (Or.inl Relation.ReflTransGen.refl))
  have hYS : Y ∉ S := fun h => hS Y h ((mem_descXY G X Y).mpr (Or.inr Relation.ReflTransGen.refl))
  have hforbS : ∀ v ∈ S, (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y := by
    intro v hv hfv
    rcases forb_subset_deX G X Y hfv with ⟨⟨a, ha, hav⟩, _⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact hS v hv ((mem_descXY G X Y).mpr (Or.inl hav))
  have hvalid_iff : IsValidAdjSet G X Y S ↔
      ¬ ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y),
          IsDirOpen (pbdRel G X Y) (obsSet S) w ∧
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w := by
    have heq := walk_path_dsep_equiv (pbdRel_acyclic G X Y)
      (a := (Sum.inl X : Fin n ⊕ Fin m)) (b := Sum.inl Y)
      (fun h => hXY (Sum.inl.inj h)) (C := obsSet S)
      (by simp [obsSet, hXS]) (by simp [obsSet, hYS])
    have hdsep_iff : DSep (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) (obsSet S) ↔
        ¬ ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y),
            w.IsSimple ∧ IsAncOpen (pbdRel G X Y) (obsSet S) w := by
      unfold DSep
      push_neg
      rfl
    constructor
    · intro h
      rw [← (heq.1.trans heq.2)]
      exact hdsep_iff.mp h.2.2.2
    · intro h
      refine ⟨hXS, hYS, hforbS, hdsep_iff.mpr ?_⟩
      rwa [heq.1.trans heq.2]
  rw [hvalid_iff]
  apply not_congr
  set Sbar := insert X (insert Y S)
  set Cbar := obsSet (m := m) Sbar
  have hS_sub_Cbar : obsSet (m := m) S ⊆ Cbar := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
  constructor
  · rintro ⟨w, hdir, hnoXY⟩
    have hw_pos : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hXY
      | cons _ _ => exact Nat.succ_pos _
    have hsb_w : w.StartsBwd := by
      rcases DAGWalk.startsFwd_or_bwd w hw_pos with hsf | hsb
      · exfalso
        rcases DAGWalk.split_first_internal (fun x => x ∈ obsSet S) w with hnoC | ⟨v, p, q, hp, hq, hv, hnp, rfl⟩
        · have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hdir hnoC
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf
          exact pbd_no_directed_XY G X Y hXY (DAGWalk.allFwd_reaches hall)
        · have hopen_p := ((DAGWalk.isOpenWith_append_iff hp hq).mp hdir).1
          have hsf_p : p.StartsFwd := (DAGWalk.startsFwd_append hp q).mp hsf
          have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hopen_p hnp
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf_p
          rcases hv with ⟨sv, hsv, rfl⟩
          exact hS sv hsv ((mem_descXY G X Y).mpr (Or.inl ((DAGWalk.allFwd_reaches hall).mono (fun _ _ h => h.1))))
      · exact hsb
    have hef_w : w.EndsFwd := by
      have hdir_rev : IsDirOpen (pbdRel G X Y) (obsSet S) w.reverse :=
        (DAGWalk.isOpenWith_reverse_iff w).mpr hdir
      rw [← DAGWalk.startsBwd_reverse]
      rcases DAGWalk.startsFwd_or_bwd w.reverse (by simpa using hw_pos) with hsf | hsb
      · exfalso
        rcases DAGWalk.split_first_internal (fun x => x ∈ obsSet S) w.reverse with hnoC | ⟨v, p, q, hp, hq, hv, hnp, heq⟩
        · have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hdir_rev hnoC
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf
          exact hnoYX ((DAGWalk.allFwd_reaches hall).mono (fun _ _ h => h.1))
        · rw [heq] at hdir_rev hsf
          have hopen_p := ((DAGWalk.isOpenWith_append_iff hp hq).mp hdir_rev).1
          have hsf_p : p.StartsFwd := (DAGWalk.startsFwd_append hp q).mp hsf
          have hcf := DAGWalk.dirOpen_no_coll_is_colliderFree hopen_p hnp
          have hall := DAGWalk.allFwd_of_colliderFree_startsFwd (pbdRel_acyclic G X Y) hcf hsf_p
          rcases hv with ⟨sv, hsv, rfl⟩
          exact hS sv hsv ((mem_descXY G X Y).mpr (Or.inr ((DAGWalk.allFwd_reaches hall).mono (fun _ _ h => h.1))))
      · exact hsb
    suffices ∀ k (u : Fin n) (w' : DAGWalk (pbdRel G X Y) (Sum.inl u) (Sum.inl Y)),
        w'.length ≤ k → u ∈ Sbar → w'.StartsBwd → w'.EndsFwd →
        IsDirOpen (pbdRel G X Y) (obsSet S) w' →
        DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w' →
        Reaches (DistrictEdge G X Y S) u Y from
      this w.length X w le_rfl (Finset.mem_insert_self X _) hsb_w hef_w hdir hnoXY
    intro k
    induction k with
    | zero =>
      intro u w' hlen _ hsb
      cases w' with
      | nil => exact absurd hsb id
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro u w' hlen hu hsb hef hdir' hnoXY'
      rcases DAGWalk.split_first_internal (fun x => x ∈ Cbar) w' with hnoCbar | ⟨v, p, q, hp, hq, hvCbar, hnp, rfl⟩
      · by_cases huY : u = Y
        · subst huY; exact Relation.ReflTransGen.refl
        · apply Relation.ReflTransGen.single
          refine ⟨hu, Finset.mem_insert_of_mem (Finset.mem_insert_self Y _), huY, ?_⟩
          rw [hasConfoundingArc_iff_walk]
          have hSbar_eq : insert u (insert Y ((Sbar.erase u).erase Y)) = Sbar := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_erase]
            have hYmem : Y ∈ Sbar := Finset.mem_insert_of_mem (Finset.mem_insert_self Y _)
            constructor
            · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
            · intro hz
              by_cases hzu : z = u
              · exact Or.inl hzu
              · by_cases hzY : z = Y
                · exact Or.inr (Or.inl hzY)
                · exact Or.inr (Or.inr ⟨hzY, hzu, hz⟩)
          rw [hSbar_eq]
          exact ⟨w'.map (fun _ _ h => h.1),
            DAGWalk.map_startsBwd (fun _ _ h => h.1) hsb,
            DAGWalk.map_endsFwd (fun _ _ h => h.1) hef,
            DAGWalk.map_colliderFree_of_dirOpen G.acyclic (fun _ _ h => h.1) hS_sub_Cbar hdir' hnoCbar⟩
      · have hnoXY_split := (DAGWalk.internalSatisfies_append_iff hp hq).mp hnoXY'
        rcases hvCbar with ⟨sv, hsvbar, rfl⟩
        have hsvbar' : sv ∈ Sbar := Finset.mem_coe.mp hsvbar
        have hsv : sv ∈ S := by
          simp only [Sbar, Finset.mem_insert] at hsvbar'
          rcases hsvbar' with rfl | rfl | hmem
          · exact absurd rfl hnoXY_split.2.2.1
          · exact absurd rfl hnoXY_split.2.2.2
          · exact hmem
        have hdir_split := (DAGWalk.isOpenWith_append_iff hp hq).mp hdir'
        have hcoll : p.EndsFwd ∧ q.StartsBwd := by
          by_contra hnc
          have hcond := hdir_split.2.2
          rw [if_neg hnc] at hcond
          exact hcond (mem_obsSet.mpr hsv)
        have hstep_uv : Reaches (DistrictEdge G X Y S) u sv := by
          by_cases husv : u = sv
          · subst husv; exact Relation.ReflTransGen.refl
          · apply Relation.ReflTransGen.single
            refine ⟨hu, Finset.mem_coe.mp hsvbar, husv, ?_⟩
            rw [hasConfoundingArc_iff_walk]
            have hSbar_eq : insert u (insert sv ((Sbar.erase u).erase sv)) = Sbar := by
              ext z
              simp only [Finset.mem_insert, Finset.mem_erase]
              have hsvb : sv ∈ Sbar := Finset.mem_coe.mp hsvbar
              constructor
              · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
              · intro hz
                by_cases hzu : z = u
                · exact Or.inl hzu
                · by_cases hzsv : z = sv
                  · exact Or.inr (Or.inl hzsv)
                  · exact Or.inr (Or.inr ⟨hzsv, hzu, hz⟩)
            rw [hSbar_eq]
            exact ⟨p.map (fun _ _ h => h.1),
              DAGWalk.map_startsBwd (fun _ _ h => h.1) ((DAGWalk.startsBwd_append hp q).mp hsb),
              DAGWalk.map_endsFwd (fun _ _ h => h.1) hcoll.1,
              DAGWalk.map_colliderFree_of_dirOpen G.acyclic (fun _ _ h => h.1) hS_sub_Cbar hdir_split.1 hnp⟩
        have hqlen : q.length ≤ k := by simp at hlen; omega
        have hef_q : q.EndsFwd := (DAGWalk.endsFwd_append p hq).mp hef
        exact hstep_uv.trans (ih sv q hqlen (Finset.mem_coe.mp hsvbar) hcoll.2 hef_q hdir_split.2.1 hnoXY_split.2.1)
  · intro hreach
    have hdsymm : ∀ u v, DistrictEdge G X Y S u v → DistrictEdge G X Y S v u := by
      intro u v ⟨hu, hv, hne, harc⟩
      refine ⟨hv, hu, hne.symm, ?_⟩
      rw [hasConfoundingArc_symm, Finset.erase_right_comm]
      exact harc
    have hw_dist : ∃ d : DAGWalk (DistrictEdge G X Y S) X Y,
        DAGWalk.InternalSatisfies (fun v => v ≠ X ∧ v ≠ Y) d := by
      rcases DAGWalk.exists_allFwd_of_reaches hreach with ⟨hd0, _⟩
      suffices ∀ k (d : DAGWalk (DistrictEdge G X Y S) X Y), d.length ≤ k →
          ∃ d' : DAGWalk (DistrictEdge G X Y S) X Y,
            DAGWalk.InternalSatisfies (fun v => v ≠ X ∧ v ≠ Y) d' from
        this hd0.length hd0 le_rfl
      intro k
      induction k with
      | zero =>
        intro d hlen
        cases d with
        | nil => exact absurd rfl hXY
        | cons _ _ => simp at hlen
      | succ k ih =>
        intro d hlen
        rcases DAGWalk.split_first_internal (fun v => v = X ∨ v = Y) d with hsat | ⟨v, p, q, hp, hq, hv, _, rfl⟩
        · refine ⟨d, ?_⟩
          rw [DAGWalk.internalSatisfies_eq_isOpenWith] at hsat ⊢
          exact DAGWalk.isOpenWith_mono (fun _ h => not_or.mp h) (fun _ h => not_or.mp h) d hsat
        · rcases hv with rfl | rfl
          · exact ih q (by simp at hlen; omega)
          · exact ih p (by simp at hlen; omega)
    rcases hw_dist with ⟨d, hd_noXY⟩
    have hlift_edge : ∀ u v, DistrictEdge G X Y S u v →
        ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl u) (Sum.inl v),
          0 < w.length ∧ w.StartsBwd ∧ w.EndsFwd ∧
          IsDirOpen (pbdRel G X Y) (obsSet S) w ∧
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w := by
      intro u v ⟨hu, hv, huv, harc⟩
      rw [hasConfoundingArc_iff_walk] at harc
      have hSbar_eq : insert u (insert v ((Sbar.erase u).erase v)) = Sbar := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · exact Or.inr (Or.inr ⟨hzv, hzu, hz⟩)
      rw [hSbar_eq] at harc
      rcases harc with ⟨w, hsb, hef, hcf⟩
      have hlift_w : ∀ {a b : Fin n ⊕ Fin m} (w' : DAGWalk G.edge a b),
          (a = Sum.inl X → ¬ w'.StartsFwd) →
          (b = Sum.inl X → ¬ w'.EndsBwd) →
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X) w' →
          ∃ w'' : DAGWalk (pbdRel G X Y) a b,
            w''.length = w'.length ∧
            (w''.StartsBwd ↔ w'.StartsBwd) ∧
            (w''.EndsFwd ↔ w'.EndsFwd) ∧
            (∀ C N, DAGWalk.IsOpenWith G.edge C N w' → DAGWalk.IsOpenWith (pbdRel G X Y) C N w'') ∧
            (∀ P, DAGWalk.InternalSatisfies P w' → DAGWalk.InternalSatisfies P w'') := by
        intro a b w'
        induction w' with
        | nil =>
          intro _ _ _
          exact ⟨.nil, rfl, Iff.rfl, Iff.rfl, fun _ _ _ => trivial, fun _ _ => trivial⟩
        | @cons a₁ mid b₁ h₁ rest ih =>
          intro ha hb hint
          have h1_pbd : Adj (pbdRel G X Y) a₁ mid := by
            rcases h₁ with hfwd | hbwd
            · refine Or.inl ⟨hfwd, ?_⟩
              rintro ⟨rfl, _⟩
              exact ha rfl hfwd
            · refine Or.inr ⟨hbwd, ?_⟩
              rintro ⟨hmidX, _⟩
              cases rest with
              | nil => exact hb hmidX hbwd
              | cons _ _ => exact hint.1 hmidX
          have hrest_a : mid = Sum.inl X → ¬ rest.StartsFwd := by
            intro hmidX
            cases rest with
            | nil => exact id
            | cons _ _ => exact absurd hmidX hint.1
          have hrest_b : b₁ = Sum.inl X → ¬ rest.EndsBwd := by
            intro hbX
            cases rest with
            | nil => exact id
            | cons _ _ => exact hb hbX
          have hrest_int : DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X) rest := by
            cases rest with
            | nil => trivial
            | cons _ _ => exact hint.2
          rcases ih hrest_a hrest_b hrest_int with ⟨w'', hlen, hsb'', hef'', hopen'', hint''⟩
          refine ⟨.cons h1_pbd w'', by simp [hlen], ?_, ?_, ?_, ?_⟩
          · dsimp [DAGWalk.StartsBwd]
            constructor
            · intro h; exact h.1
            · intro h
              rcases h1_pbd with h1f | h1b
              · exact absurd h (acyclic_asymm G.acyclic h1f.1)
              · exact h1b
          · cases rest with
            | nil =>
              cases w'' with
              | nil =>
                dsimp [DAGWalk.EndsFwd]
                constructor
                · intro h; exact h.1
                · intro h
                  rcases h1_pbd with h1f | h1b
                  · exact h1f
                  · exact absurd h (acyclic_asymm G.acyclic h1b.1)
              | cons _ _ => simp at hlen
            | cons _ _ =>
              cases w'' with
              | nil => simp at hlen
              | cons _ _ => exact hef''
          · intro C N ho
            cases rest with
            | nil =>
              cases w'' with
              | nil => trivial
              | cons _ _ => simp at hlen
            | @cons _ next _ h₂ r =>
              cases w'' with
              | nil => simp at hlen
              | @cons _ next'' _ h₂'' r'' =>
                dsimp [DAGWalk.IsOpenWith] at ho ⊢
                have hiff_c : (pbdRel G X Y a₁ mid ∧ pbdRel G X Y next'' mid) ↔ (G.edge a₁ mid ∧ G.edge next mid) := by
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨h1.1, hsb''.mp h2⟩
                  · rintro ⟨h1, h2⟩
                    have h1' : pbdRel G X Y a₁ mid := by
                      rcases h1_pbd with ha1 | ha1
                      · exact ha1
                      · exact absurd h1 (acyclic_asymm G.acyclic ha1.1)
                    exact ⟨h1', hsb''.mpr h2⟩
                by_cases hc : G.edge a₁ mid ∧ G.edge next mid
                · rw [if_pos hc] at ho; rw [if_pos (hiff_c.mpr hc)]; exact ⟨ho.1, hopen'' C N ho.2⟩
                · rw [if_neg hc] at ho; rw [if_neg (fun h => hc (hiff_c.mp h))]; exact ⟨ho.1, hopen'' C N ho.2⟩
          · intro P hP
            cases rest with
            | nil =>
              cases w'' with
              | nil => trivial
              | cons _ _ => simp at hlen
            | cons _ _ =>
              cases w'' with
              | nil => simp at hlen
              | cons _ _ => exact ⟨hP.1, hint'' P hP.2⟩
      have hnotX_int : DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X) w := by
        rw [DAGWalk.internalSatisfies_eq_isOpenWith]
        exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h)
          (fun _ h hX => by subst hX; exact h (mem_obsSet.mpr (Finset.mem_insert_self X _))) w hcf
      rcases hlift_w w (fun _ hf => DAGWalk.startsFwd_not_bwd G.acyclic hf hsb)
        (fun _ hb => DAGWalk.endsFwd_not_bwd G.acyclic hef hb) hnotX_int with
        ⟨w'', hlen'', hsb'', hef'', hopen'', hint''⟩
      have hpos : 0 < w''.length := by
        cases w with
        | nil => exact absurd hsb id
        | cons _ _ => simp [hlen'']
      refine ⟨w'', hpos, hsb''.mpr hsb, hef''.mpr hef, ?_, ?_⟩
      · have hcf'' := hopen'' _ _ hcf
        exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h)
          (fun _ h hS' => h (hS_sub_Cbar hS')) w'' hcf''
      · apply hint''
        rw [DAGWalk.internalSatisfies_eq_isOpenWith]
        exact DAGWalk.isOpenWith_mono (fun _ h => False.elim h)
          (fun _ h => ⟨fun hX => by subst hX; exact h (mem_obsSet.mpr (Finset.mem_insert_self X _)),
                       fun hY => by subst hY; exact h (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self Y _)))⟩)
          w hcf
    suffices ∀ {u v : Fin n} (d' : DAGWalk (DistrictEdge G X Y S) u v),
        0 < d'.length →
        DAGWalk.InternalSatisfies (fun x => x ∈ S) d' →
        ∃ w : DAGWalk (pbdRel G X Y) (Sum.inl u) (Sum.inl v),
          0 < w.length ∧ w.StartsBwd ∧ w.EndsFwd ∧
          IsDirOpen (pbdRel G X Y) (obsSet S) w ∧
          DAGWalk.InternalSatisfies (fun x => x ≠ Sum.inl X ∧ x ≠ Sum.inl Y) w by
      have hdpos : 0 < d.length := by
        cases d with | nil => exact absurd rfl hXY | cons _ _ => exact Nat.succ_pos _
      have hd_in_S_gen : ∀ {u v : Fin n} (d' : DAGWalk (DistrictEdge G X Y S) u v),
          DAGWalk.InternalSatisfies (fun x => x ≠ X ∧ x ≠ Y) d' →
          DAGWalk.InternalSatisfies (fun x => x ∈ S) d' := by
        intro u v d'
        induction d' with
        | nil => intro _; trivial
        | @cons u₁ mid _ h₁ rest ih =>
          cases rest with
          | nil => intro _; trivial
          | cons h₂ r =>
            intro hno
            have hvbar : mid ∈ Sbar := h₁.elim (fun h => h.2.1) (fun h => h.1)
            have hvS : mid ∈ S := by
              simp only [Sbar, Finset.mem_insert] at hvbar
              rcases hvbar with hX | hY | hS'
              · exact absurd hX hno.1.1
              · exact absurd hY hno.1.2
              · exact hS'
            exact ⟨hvS, ih hno.2⟩
      rcases this d hdpos (hd_in_S_gen d hd_noXY) with ⟨w, _, _, _, hdir, hnoXY⟩
      exact ⟨w, hdir, hnoXY⟩
    intro u v d'
    induction d' with
    | nil => intro h; exact absurd h (Nat.lt_irrefl 0)
    | @cons u₁ mid _ h₁ rest ih =>
      intro _ hint
      have hde₁ : DistrictEdge G X Y S u₁ mid := h₁.elim id (hdsymm mid u₁)
      rcases hlift_edge u₁ mid hde₁ with ⟨w₁, hl₁, hsb₁, hef₁, hdir₁, hnoXY₁⟩
      cases rest with
      | nil => exact ⟨w₁, hl₁, hsb₁, hef₁, hdir₁, hnoXY₁⟩
      | cons h₂ r =>
        rcases ih (Nat.succ_pos _) hint.2 with ⟨w₂, hl₂, hsb₂, hef₂, hdir₂, hnoXY₂⟩
        refine ⟨w₁.append w₂, by simp; omega,
          (DAGWalk.startsBwd_append hl₁ w₂).mpr hsb₁,
          (DAGWalk.endsFwd_append w₁ hl₂).mpr hef₂, ?_, ?_⟩
        · rw [IsDirOpen, DAGWalk.isOpenWith_append_iff hl₁ hl₂]
          refine ⟨hdir₁, hdir₂, ?_⟩
          rw [if_pos ⟨hef₁, hsb₂⟩]
          exact mem_obsSet.mpr hint.1
        · rw [DAGWalk.internalSatisfies_append_iff hl₁ hl₂]
          refine ⟨hnoXY₁, hnoXY₂, ?_, ?_⟩
          · intro hX; exact hXS (Sum.inl.inj hX ▸ hint.1)
          · intro hY; exact hYS (Sum.inl.inj hY ▸ hint.1)

/-- Helper for L2.3 Step 1: on an ancestrally `C`-open walk ending at `b`, any step `R u v`
implies `u ∈ an R (C ∪ {b})`. -/
private lemma mem_an_of_startsFwd_ancOpen {R : W → W → Prop} {C : Set W} {a b : W} (w : DAGWalk R a b)
    (ho : IsAncOpen R C w) (hs : w.StartsFwd) :
    a ∈ an R (C ∪ {b}) := by
  induction w with
  | nil => exact absurd hs id
  | cons h₁ rest ih =>
    cases rest with
    | nil => exact ⟨_, Or.inr rfl, Relation.ReflTransGen.single hs⟩
    | cons h₂ r =>
      dsimp [IsAncOpen, DAGWalk.IsOpenWith] at ho
      rcases h₂ with hfwd | hbwd
      · exact an_trans (Relation.ReflTransGen.single hs) (ih ho.2 hfwd)
      · rw [if_pos ⟨hs, hbwd⟩] at ho
        exact an_trans (Relation.ReflTransGen.single hs)
          (an_mono (fun _ _ h => h) Set.subset_union_left ho.1)

/-- Bad-collider count for L2.3 Step 2. -/
private noncomputable def badColliderCount {R : W → W → Prop} (GoodColl : W → Prop) :
    {u v : W} → DAGWalk R u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | u, _, .cons (v := v) _ (.cons (v := x) h₂ rest) =>
      (if R u v ∧ R x v ∧ ¬ GoodColl v then 1 else 0) + badColliderCount GoodColl (.cons h₂ rest)

private lemma badColliderCount_append {R : W → W → Prop} (GoodColl : W → Prop)
    {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c} (hp : 0 < p.length) (hq : 0 < q.length) :
    badColliderCount GoodColl (p.append q) =
      badColliderCount GoodColl p + badColliderCount GoodColl q +
      (if p.EndsFwd ∧ q.StartsBwd ∧ ¬ GoodColl b then 1 else 0) := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons h₁ p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons _ _ =>
        simp [DAGWalk.append, badColliderCount, DAGWalk.EndsFwd, DAGWalk.StartsBwd]
        omega
    | cons h₂ r =>
      simp only [DAGWalk.append, badColliderCount, DAGWalk.EndsFwd]
      have hih := ih (q := q) (Nat.succ_pos _) hq
      rw [DAGWalk.append] at hih
      rw [hih]
      omega

private lemma badColliderCount_zero_of_allFwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) (GoodColl : W → Prop)
    {a b : W} {w : DAGWalk R a b} (hf : DAGWalk.AllFwd w) :
    badColliderCount GoodColl w = 0 := by
  induction w with
  | nil => rfl
  | @cons u₁ v₁ _ _ rest ih =>
    cases rest with
    | nil => rfl
    | @cons _ x₁ _ _ _ =>
      dsimp [badColliderCount]
      have hnc : ¬ (R u₁ v₁ ∧ R x₁ v₁ ∧ ¬ GoodColl v₁) :=
        fun h => acyclic_asymm hac hf.2.1 h.2.1
      rw [if_neg hnc, zero_add]
      exact ih hf.2

private lemma badColliderCount_reverse {R : W → W → Prop} (GoodColl : W → Prop)
    {a b : W} (w : DAGWalk R a b) :
    badColliderCount GoodColl w.reverse = badColliderCount GoodColl w := by
  induction w with
  | nil => rfl
  | @cons u₁ v₁ _ h p ih =>
    cases p with
    | nil => simp [DAGWalk.reverse, DAGWalk.append, badColliderCount]
    | @cons _ x₁ _ h₂ r =>
      have hp' : 0 < (DAGWalk.cons h₂ r).reverse.length := by simp
      rw [DAGWalk.reverse, badColliderCount_append GoodColl hp' (q := .cons h.symm .nil) (Nat.succ_pos 0), ih]
      simp only [badColliderCount, DAGWalk.endsFwd_reverse, DAGWalk.StartsBwd]
      by_cases h1 : R u₁ v₁ <;> by_cases h2 : R x₁ v₁ <;> by_cases h3 : GoodColl v₁ <;> (simp [h1, h2, h3]; try omega)

private lemma isOpenWith_of_badColliderCount_zero {R : W → W → Prop}
    {GoodColl Extra NonColl : W → Prop} {a b : W} {w : DAGWalk R a b}
    (h0 : badColliderCount GoodColl w = 0)
    (hgood : DAGWalk.IsOpenWith R (fun x => GoodColl x ∨ Extra x) NonColl w) :
    DAGWalk.IsOpenWith R GoodColl NonColl w := by
  induction w with
  | nil => trivial
  | @cons u₁ v₁ _ _ rest ih =>
    cases rest with
    | nil => trivial
    | @cons _ x₁ _ _ _ =>
      dsimp [badColliderCount, DAGWalk.IsOpenWith] at h0 hgood ⊢
      split_ifs with hc
      · by_cases hgc : GoodColl v₁
        · exact ⟨hgc, ih (by split_ifs at h0 <;> omega) hgood.2⟩
        · rw [if_pos ⟨hc.1, hc.2, hgc⟩] at h0; omega
      · rw [if_neg hc] at hgood
        exact ⟨hgood.1, ih (by split_ifs at h0 <;> omega) hgood.2⟩

private lemma split_first_badCollider {R : W → W → Prop} (GoodColl : W → Prop)
    {a b : W} (w : DAGWalk R a b) (hpos : 0 < badColliderCount GoodColl w) :
    ∃ (v : W) (p : DAGWalk R a v) (q : DAGWalk R v b),
      0 < p.length ∧ 0 < q.length ∧ p.EndsFwd ∧ q.StartsBwd ∧ ¬ GoodColl v ∧
      w = p.append q := by
  induction w with
  | nil => simp [badColliderCount] at hpos
  | @cons u₁ v₁ _ h₁ rest ih =>
    cases rest with
    | nil => simp [badColliderCount] at hpos
    | @cons _ x₁ _ h₂ r =>
      dsimp [badColliderCount] at hpos
      by_cases hbad : R u₁ v₁ ∧ R x₁ v₁ ∧ ¬ GoodColl v₁
      · exact ⟨v₁, .cons h₁ .nil, .cons h₂ r, Nat.succ_pos 0, Nat.succ_pos _, hbad.1, hbad.2.1, hbad.2.2, rfl⟩
      · rw [if_neg hbad, zero_add] at hpos
        rcases ih hpos with ⟨v, p, q, hp, hq, hef, hsb, hng, heq⟩
        refine ⟨v, .cons h₁ p, q, Nat.succ_pos _, hq, ?_, hsb, hng, by rw [heq]; rfl⟩
        cases p with
        | nil => exact absurd hp (Nat.lt_irrefl 0)
        | cons _ _ => exact hef

/-- Lemma L2.3: `Adjust_VLT` Completeness under `Y ∉ an(X)`. -/
lemma adjustVLT_complete {n m : ℕ} (G : CausalDAG n m) {X Y : Fin n} (hXY : X ≠ Y)
    (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X)) :
    (∃ S : Finset (Fin n), IsValidAdjSet G X Y S) ↔ IsValidAdjSet G X Y (AdjustVLT G X Y) := by
  constructor
  · rintro ⟨S₀, hS₀⟩
    -- Step 1: Ancestral restriction `S₁ := S₀ ∩ an({X, Y}) ⊆ AdjustVLT`
    set S₁ : Finset (Fin n) := S₀.filter (fun v => (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y})
    have hS₁_sub_S₀ : S₁ ⊆ S₀ := Finset.filter_subset _ _
    have hS₁_sub_Z : S₁ ⊆ AdjustVLT G X Y := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [adjustVLT_eq_of_no_Y_to_X G X Y hnoYX]
      exact ⟨fun h => hS₀.1 (h ▸ hv.1), fun h => hS₀.2.1 (h ▸ hv.1), hv.2, hS₀.2.2.1 v hv.1⟩
    have hS₁_valid : IsValidAdjSet G X Y S₁ := by
      refine ⟨fun h => hS₀.1 (hS₁_sub_S₀ h), fun h => hS₀.2.1 (hS₁_sub_S₀ h),
              fun v hv => hS₀.2.2.1 v (hS₁_sub_S₀ hv), ?_⟩
      intro w hsimple ho
      apply hS₀.2.2.2 w hsimple
      -- Every internal non-collider on `w` lies in `an_G({X, Y})`, hence outside `S₀`!
      have hmem_an_all : ∀ {u : Fin n ⊕ Fin m} (p : DAGWalk (pbdRel G X Y) (Sum.inl X) u)
          (q : DAGWalk (pbdRel G X Y) u (Sum.inl Y)),
          0 < p.length → 0 < q.length →
          IsAncOpen (pbdRel G X Y) (obsSet S₁) (p.append q) →
          ¬ (p.EndsFwd ∧ q.StartsBwd) →
          u ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
        intro u p q hp hq hop hnc
        have hsp := (DAGWalk.isOpenWith_append_iff hp hq).mp hop
        have hS₁_an : an (pbdRel G X Y) (obsSet S₁ ∪ {Sum.inl Y}) ⊆ an G.edge {Sum.inl X, Sum.inl Y} := by
          rintro z ⟨c, hc, hzc⟩
          have hzcG := hzc.mono (fun _ _ h => h.1)
          rcases hc with ⟨sv, hsv, rfl⟩ | rfl
          · exact an_trans hzcG ((Finset.mem_filter.mp hsv).2)
          · exact ⟨Sum.inl Y, Or.inr rfl, hzcG⟩
        have hS₁_anX : an (pbdRel G X Y) (obsSet S₁ ∪ {Sum.inl X}) ⊆ an G.edge {Sum.inl X, Sum.inl Y} := by
          rintro z ⟨c, hc, hzc⟩
          have hzcG := hzc.mono (fun _ _ h => h.1)
          rcases hc with ⟨sv, hsv, rfl⟩ | rfl
          · exact an_trans hzcG ((Finset.mem_filter.mp hsv).2)
          · exact ⟨Sum.inl X, Or.inl rfl, hzcG⟩
        rcases DAGWalk.startsFwd_or_bwd q hq with hqf | hqb
        · exact hS₁_an (mem_an_of_startsFwd_ancOpen q hsp.2.1 hqf)
        · have hnpf : ¬ p.EndsFwd := fun h => hnc ⟨h, hqb⟩
          have hpeb : p.EndsBwd := (DAGWalk.endsFwd_or_bwd p hp).resolve_left hnpf
          have hrev_sf : p.reverse.StartsFwd := (DAGWalk.startsFwd_reverse p).mpr hpeb
          have hrev_o : IsAncOpen (pbdRel G X Y) (obsSet S₁) p.reverse :=
            (DAGWalk.isOpenWith_reverse_iff p).mpr hsp.1
          exact hS₁_anX (mem_an_of_startsFwd_ancOpen p.reverse hrev_o hrev_sf)
      -- Convert `IsAncOpen S₁ w` to `IsAncOpen S₀ w` by induction on `q.length`
      suffices ∀ {a : Fin n ⊕ Fin m} (k : ℕ) (p : DAGWalk (pbdRel G X Y) (Sum.inl X) a)
          (q : DAGWalk (pbdRel G X Y) a (Sum.inl Y)),
          q.length ≤ k →
          IsAncOpen (pbdRel G X Y) (obsSet S₁) (p.append q) →
          IsAncOpen (pbdRel G X Y) (obsSet S₀) q from
        this w.length .nil w le_rfl ho
      intro a k
      induction k generalizing a with
      | zero =>
        intro p q hqlen _
        cases q with
        | nil => trivial
        | cons _ _ => simp at hqlen
      | succ k ih =>
        intro p q hqlen hop
        cases q with
        | nil => trivial
        | @cons _ mid _ h₁ rest =>
          cases rest with
          | nil => trivial
          | @cons _ nxt _ h₂ r =>
            have hpeq : p.append (.cons h₁ (.cons h₂ r)) =
                (p.append (.cons h₁ .nil)).append (.cons h₂ r) := by
              rw [DAGWalk.append_assoc]; rfl
            have hopen_q : IsAncOpen (pbdRel G X Y) (obsSet S₁) (.cons h₁ (.cons h₂ r)) := by
              cases p with
              | nil => exact hop
              | cons hp1 pr =>
                exact ((DAGWalk.isOpenWith_append_iff (p := .cons hp1 pr) (q := .cons h₁ (.cons h₂ r))
                  (Nat.succ_pos _) (Nat.succ_pos _)).mp hop).2.1
            dsimp [IsAncOpen, DAGWalk.IsOpenWith] at hopen_q ⊢
            refine ⟨?_, ih (p.append (.cons h₁ .nil)) (.cons h₂ r)
              (by simp only [DAGWalk.length_cons] at hqlen ⊢; omega) (by rw [← hpeq]; exact hop)⟩
            split_ifs with hc
            · rw [if_pos hc] at hopen_q
              exact an_mono (fun _ _ h => h) (fun x hx => by
                rcases hx with ⟨sv, hsv, rfl⟩; exact mem_obsSet.mpr (hS₁_sub_S₀ hsv)) hopen_q.1
            · rw [if_neg hc] at hopen_q
              intro hmem0
              rcases hmem0 with ⟨sv, hsv0, heq⟩
              have hmid_an : mid ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
                rw [hpeq] at hop
                apply hmem_an_all (p.append (.cons h₁ .nil)) (.cons h₂ r) (by simp) (Nat.succ_pos _) hop
                rw [DAGWalk.endsFwd_append p (q := .cons h₁ .nil) (Nat.succ_pos 0)]
                exact hc
              dsimp at heq
              subst heq
              have hsv1 : sv ∈ S₁ := Finset.mem_filter.mpr ⟨hsv0, hmid_an⟩
              exact hopen_q.1 (mem_obsSet.mpr hsv1)
    -- Step 2: Inductive collider splicing from `Z := AdjustVLT` to `S₁`
    set Z := AdjustVLT G X Y
    have hZ_XZ : X ∉ Z := fun h => ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX X).mp h).1 rfl
    have hZ_YZ : Y ∉ Z := fun h => ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX Y).mp h).2.1 rfl
    have hZ_forb : ∀ v ∈ Z, (Sum.inl v : Fin n ⊕ Fin m) ∉ forb G X Y :=
      fun v hv => ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX v).mp hv).2.2.2
    refine ⟨hZ_XZ, hZ_YZ, hZ_forb, ?_⟩
    by_contra hnotdsep
    unfold DSep at hnotdsep
    push_neg at hnotdsep
    rcases hnotdsep with ⟨w_s, _, hw_anc⟩
    have heqZ := walk_path_dsep_equiv (pbdRel_acyclic G X Y)
      (a := (Sum.inl X : Fin n ⊕ Fin m)) (b := Sum.inl Y)
      (fun h => hXY (Sum.inl.inj h)) (C := obsSet Z)
      (by simp [obsSet, hZ_XZ]) (by simp [obsSet, hZ_YZ])
    rcases heqZ.2.mp ⟨w_s, hw_anc⟩ with ⟨w₀, hw₀_dir, _⟩
    set GoodColl : Fin n ⊕ Fin m → Prop := fun x => x ∈ an (pbdRel G X Y) (obsSet S₁)
    set IsGood : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y) → Prop :=
      DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z) (fun x => x ∉ obsSet S₁)
    have hw₀_good : IsGood w₀ :=
      DAGWalk.isOpenWith_mono (fun _ h => Or.inr h)
        (fun _ h h1 => h (by rcases h1 with ⟨v, hv, rfl⟩; exact mem_obsSet.mpr (hS₁_sub_Z hv)))
        w₀ hw₀_dir
    suffices ∀ k (w : DAGWalk (pbdRel G X Y) (Sum.inl X) (Sum.inl Y)),
        badColliderCount GoodColl w ≤ k → IsGood w → False from
      this (badColliderCount GoodColl w₀) w₀ le_rfl hw₀_good
    intro k
    induction k with
    | zero =>
      intro w hbad hgood
      have hw_anc1 : IsAncOpen (pbdRel G X Y) (obsSet S₁) w :=
        isOpenWith_of_badColliderCount_zero (Nat.eq_zero_of_le_zero hbad) hgood
      have heq1 := walk_path_dsep_equiv (pbdRel_acyclic G X Y)
        (a := (Sum.inl X : Fin n ⊕ Fin m)) (b := Sum.inl Y)
        (fun h => hXY (Sum.inl.inj h)) (C := obsSet S₁)
        (by simp [obsSet, hS₁_valid.1]) (by simp [obsSet, hS₁_valid.2.1])
      rcases heq1.1.mpr ⟨w, hw_anc1⟩ with ⟨ws, hsimp, hanc⟩
      exact hS₁_valid.2.2.2 ws hsimp hanc
    | succ k ih =>
      intro w hbad hgood
      by_cases h0 : badColliderCount GoodColl w = 0
      · exact ih w (by omega) hgood
      · rcases split_first_badCollider GoodColl w (Nat.pos_of_ne_zero h0) with
          ⟨v, p, q, hp, hq, hef, hsb, hng, rfl⟩
        have hgsplit := (DAGWalk.isOpenWith_append_iff hp hq).mp hgood
        have hvZ : v ∈ obsSet Z := by
          have hc := hgsplit.2.2
          rw [if_pos ⟨hef, hsb⟩] at hc
          exact hc.resolve_left hng
        rcases hvZ with ⟨zv, hzvZ, rfl⟩
        have hzv_an : (Sum.inl zv : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} :=
          ((adjustVLT_eq_of_no_Y_to_X G X Y hnoYX zv).mp hzvZ).2.2.1
        have hzv_neXY : (Sum.inl zv : Fin n ⊕ Fin m) ∉ ({Sum.inl X, Sum.inl Y} : Set _) := by
          rintro (h | h)
          · exact hZ_XZ (Sum.inl.inj h ▸ hzvZ)
          · exact hZ_YZ (Sum.inl.inj h ▸ hzvZ)
        rcases hzv_an with ⟨target, htmem, hreach_t⟩
        rcases DAGWalk.exists_dir_walk_avoid_of_reaches (P := fun x => x = Sum.inl X ∨ x = Sum.inl Y)
          hreach_t htmem (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hzv_neXY) with
          ⟨c, dG, hdp, hdfwd, hcXY, hdsupp, hdint⟩
        have hlift_d : ∀ {u c' : Fin n ⊕ Fin m} (dw : DAGWalk G.edge u c'),
            DAGWalk.AllFwd dw → (∀ x ∈ dw.support, x ≠ c' → x ≠ Sum.inl X) →
            ∃ dw' : DAGWalk (pbdRel G X Y) u c',
              dw'.length = dw.length ∧ DAGWalk.AllFwd dw' ∧
              (∀ x ∈ dw'.support, x ∈ dw.support) := by
          intro u c' dw
          induction dw with
          | nil => intro _ _; exact ⟨.nil, rfl, trivial, fun _ h => h⟩
          | @cons u₁ nxt c₁ h₁ rest ihd =>
            intro hfd hneX
            have hu_neX : u₁ ≠ Sum.inl X := by
              have hu_nec : u₁ ≠ c₁ := fun h => by
                have hlt := G.acyclic u₁ nxt hfd.1
                have hle := reaches_topo_le G.acyclic (DAGWalk.allFwd_reaches hfd.2)
                rw [h] at hlt; omega
              exact hneX u₁ (by simp [DAGWalk.support]) hu_nec
            have h1_pbd : pbdRel G X Y u₁ nxt := ⟨hfd.1, fun h => hu_neX h.1⟩
            rcases ihd hfd.2 (fun x hx hxc => hneX x (by simp [DAGWalk.support, hx]) hxc) with
              ⟨dw', hlen', hfd', hsub'⟩
            refine ⟨.cons (Or.inl h1_pbd) dw', by simp [hlen'], ⟨h1_pbd, hfd'⟩, ?_⟩
            intro x hx
            simp only [DAGWalk.support, List.mem_cons] at hx ⊢
            exact hx.imp_right (hsub' x)
        rcases hlift_d dG hdfwd (fun x hx hxc hX => (hdsupp x hx hxc) (Or.inl hX)) with
          ⟨d, hdlen, hdfwd_pbd, hdsupp_sub⟩
        have hdp' : 0 < d.length := by omega
        have hd_noS₁ : ∀ {u : Fin n ⊕ Fin m} (dw : DAGWalk (pbdRel G X Y) u c),
            Reaches (pbdRel G X Y) (Sum.inl zv) u → DAGWalk.AllFwd dw →
            (∀ x ∈ dw.support, x ≠ c → x ∉ obsSet S₁) := by
          intro u dw hzu hfd x hx hxc hxS₁
          rcases DAGWalk.split_at_mem_support dw hx with ⟨d1, _, rfl⟩
          exact hng ⟨x, hxS₁, hzu.trans (DAGWalk.allFwd_reaches (DAGWalk.allFwd_append_left hfd))⟩
        have hzv_noS₁ : (Sum.inl zv : Fin n ⊕ Fin m) ∉ obsSet S₁ :=
          fun h => hng ⟨Sum.inl zv, h, Relation.ReflTransGen.refl⟩
        have hd_int_noS₁ : DAGWalk.InternalSatisfies (fun x => x ∉ obsSet S₁) d := by
          have hno := hd_noS₁ d Relation.ReflTransGen.refl hdfwd_pbd
          suffices ∀ {u c' : Fin n ⊕ Fin m} (dw : DAGWalk (pbdRel G X Y) u c'),
              DAGWalk.AllFwd dw → (∀ x ∈ dw.support, x ≠ c' → x ∉ obsSet S₁) →
              DAGWalk.InternalSatisfies (fun x => x ∉ obsSet S₁) dw from
            this d hdfwd_pbd hno
          intro u c' dw
          induction dw with
          | nil => intro _ _; trivial
          | @cons u₁ mid c₁ _ rest ihd =>
            intro hfd hno'
            cases rest with
            | nil => trivial
            | @cons _ nxt _ _ _ =>
              have hmid_nec : mid ≠ c₁ := fun h => by
                have hlt := pbdRel_acyclic G X Y mid nxt hfd.2.1
                have hle := reaches_topo_le (pbdRel_acyclic G X Y) (DAGWalk.allFwd_reaches hfd.2.2)
                rw [h] at hlt; omega
              exact ⟨hno' mid (by simp [DAGWalk.support]) hmid_nec,
                     ihd hfd.2 (fun x hx hxc => hno' x (List.mem_cons_of_mem u₁ hx) hxc)⟩
        have hd_good : DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z)
            (fun x => x ∉ obsSet S₁) d :=
          DAGWalk.allFwd_isOpenWith (pbdRel_acyclic G X Y) hdfwd_pbd hd_int_noS₁
        have hdsf : d.StartsFwd := DAGWalk.allFwd_startsFwd hdp' hdfwd_pbd
        have hbad_split := badColliderCount_append GoodColl hp hq
        rw [if_pos ⟨hef, hsb, hng⟩] at hbad_split
        rcases hcXY with rfl | rfl
        · have hdrp : 0 < d.reverse.length := by simpa using hdp'
          have hnef : ¬ d.reverse.EndsFwd := by
            rw [DAGWalk.endsFwd_reverse]
            exact DAGWalk.startsFwd_not_bwd (pbdRel_acyclic G X Y) hdsf
          have hnew_good : IsGood (d.reverse.append q) := by
            rw [show IsGood = DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z)
                (fun x => x ∉ obsSet S₁) from rfl,
                DAGWalk.isOpenWith_append_iff hdrp hq]
            refine ⟨(DAGWalk.isOpenWith_reverse_iff d).mpr hd_good, hgsplit.2.1, ?_⟩
            rw [if_neg (fun h => hnef h.1)]
            exact hzv_noS₁
          have hnew_bad : badColliderCount GoodColl (d.reverse.append q) ≤ k := by
            rw [badColliderCount_append GoodColl hdrp hq, badColliderCount_reverse,
                badColliderCount_zero_of_allFwd (pbdRel_acyclic G X Y) GoodColl hdfwd_pbd]
            rw [if_neg (fun h => hnef h.1)]
            omega
          exact ih (d.reverse.append q) hnew_bad hnew_good
        · have hnsb : ¬ d.StartsBwd := DAGWalk.startsFwd_not_bwd (pbdRel_acyclic G X Y) hdsf
          have hnew_good : IsGood (p.append d) := by
            rw [show IsGood = DAGWalk.IsOpenWith (pbdRel G X Y) (fun x => GoodColl x ∨ x ∈ obsSet Z)
                (fun x => x ∉ obsSet S₁) from rfl,
                DAGWalk.isOpenWith_append_iff hp hdp']
            refine ⟨hgsplit.1, hd_good, ?_⟩
            rw [if_neg (fun h => hnsb h.2)]
            exact hzv_noS₁
          have hnew_bad : badColliderCount GoodColl (p.append d) ≤ k := by
            rw [badColliderCount_append GoodColl hp hdp',
                badColliderCount_zero_of_allFwd (pbdRel_acyclic G X Y) GoodColl hdfwd_pbd]
            rw [if_neg (fun h => hnsb h.2.1)]
            omega
          exact ih (p.append d) hnew_bad hnew_good
  · intro hZ; exact ⟨AdjustVLT G X Y, hZ⟩

/-- Lemma L2.4: Ancestral support, `Z_G`-closure, and unblockability transfer of repaired primary sets. -/
lemma repaired_primary_anc_support {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    {q : Query n} {C : Finset (Fin n)} (hC : C ∈ MinPrimarySets G X Y q) :
    ∀ v ∈ C, (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl q.pair.fst, Sum.inl q.pair.snd} := by
  rw [mem_minPrimarySets] at hC
  set C' := C.filter (fun v => (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl q.pair.fst, Sum.inl q.pair.snd})
  have hsub : C' ⊆ C := Finset.filter_subset _ _
  have hC'_adm : IsAdmissibleBlocker G X Y q C' := by
    refine ⟨Finset.disjoint_of_subset_left hsub hC.1.1, ?_⟩
    intro harc
    apply hC.1.2
    rcases harc with ⟨c, ⟨w₁, hl₁, hf₁, hc₁, hi₁⟩, ⟨w₂, hl₂, hf₂, hc₂, hi₂⟩⟩
    -- Every vertex of `w₁` (resp. `w₂`) lies in `an_G({inl fst, inl snd})`, so avoiding `C'` avoids `C`!
    have havoid : ∀ {u t : Fin n ⊕ Fin m} (w : DAGWalk G.edge u t),
        DAGWalk.AllFwd w → (t = Sum.inl q.pair.fst ∨ t = Sum.inl q.pair.snd) →
        u ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C'))) →
        DAGWalk.InternalSatisfies (fun x => x ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C')))) w →
        u ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C))) ∧
        DAGWalk.InternalSatisfies (fun x => x ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C)))) w := by
      intro u t w
      induction w with
      | nil =>
        intro _ ht hu _
        refine ⟨?_, trivial⟩
        intro hmem
        apply hu
        rcases hmem with ⟨v, hv, rfl⟩
        have hv' : v ∈ insert q.pair.fst (insert q.pair.snd (q.cond ∪ C)) := Finset.mem_coe.mp hv
        refine mem_obsSet.mpr ?_
        simp only [Finset.mem_insert, Finset.mem_union] at hv' ⊢
        rcases hv' with rfl | rfl | hT | hCv
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hT))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hCv, ⟨_, ht, Relation.ReflTransGen.refl⟩⟩)))
      | @cons u₁ _ t₁ _ rest ih =>
        intro hfd ht hu hint
        have hu_an : u₁ ∈ an G.edge {Sum.inl q.pair.fst, Sum.inl q.pair.snd} :=
          ⟨t₁, ht, DAGWalk.allFwd_reaches hfd⟩
        have hu' : u₁ ∉ obsSet (insert q.pair.fst (insert q.pair.snd (q.cond ∪ C))) := by
          intro hmem
          apply hu
          rcases hmem with ⟨v, hv, heq⟩
          have hv' : v ∈ insert q.pair.fst (insert q.pair.snd (q.cond ∪ C)) := Finset.mem_coe.mp hv
          dsimp at heq; subst heq
          refine mem_obsSet.mpr ?_
          simp only [Finset.mem_insert, Finset.mem_union] at hv' ⊢
          rcases hv' with rfl | rfl | hT | hCv
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl hT))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hCv, hu_an⟩)))
        cases rest with
        | nil => exact ⟨hu', trivial⟩
        | cons _ _ =>
          have ih' := ih hfd.2 ht hint.1 hint.2
          exact ⟨hu', ⟨ih'.1, ih'.2⟩⟩
    have h1 := havoid w₁ hf₁ (Or.inl rfl) hc₁ hi₁
    have h2 := havoid w₂ hf₂ (Or.inr rfl) hc₂ hi₂
    exact ⟨c, ⟨w₁, hl₁, hf₁, h1.1, h1.2⟩, ⟨w₂, hl₂, hf₂, h2.1, h2.2⟩⟩
  have heq : C' = C := by
    by_contra hne
    exact hC.2 C' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hC'_adm
  intro v hv
  rw [← heq, Finset.mem_filter] at hv
  exact hv.2

lemma repaired_primary_subset_Z {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    {S : Finset (Fin n)} (hSZ : S ⊆ AdjustVLT G X Y)
    {q : Query n} (h1 : q.pair.fst ∈ insert X (insert Y S))
    (h2 : q.pair.snd ∈ insert X (insert Y S))
    {C : Finset (Fin n)} (hC : C ∈ MinPrimarySets G X Y q) :
    C ⊆ AdjustVLT G X Y := by
  have hbar_an : ∀ u ∈ insert X (insert Y S),
      (Sum.inl u : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
    intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hS
    · exact subset_an G.edge _ (Or.inl rfl)
    · exact subset_an G.edge _ (Or.inr rfl)
    · exact (Finset.mem_filter.mp (hSZ hS)).2.1
  intro v hv
  have hv_an_pq := repaired_primary_anc_support G X Y hC v hv
  have hv_an_XY : (Sum.inl v : Fin n ⊕ Fin m) ∈ an G.edge {Sum.inl X, Sum.inl Y} := by
    rcases hv_an_pq with ⟨a, ha, hva⟩
    rcases ha with rfl | rfl
    · exact an_trans hva (hbar_an _ h1)
    · exact an_trans hva (hbar_an _ h2)
  have hv_ndesc : v ∉ descXY G X Y := by
    have hdisj := ((mem_minPrimarySets G X Y).mp hC).1.1
    intro hmem
    exact Finset.disjoint_left.mp hdisj hv
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem)))
  rw [AdjustVLT, Finset.mem_filter]
  refine ⟨Finset.mem_univ v, hv_an_XY, ?_⟩
  intro hde
  exact hv_ndesc (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hde⟩)

lemma repaired_primary_empty_imp_district_Z {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    {S : Finset (Fin n)} (hSZ : S ⊆ AdjustVLT G X Y)
    {q : Query n} (h1 : q.pair.fst ∈ insert X (insert Y S))
    (h2 : q.pair.snd ∈ insert X (insert Y S))
    (hcond : q.cond = ((insert X (insert Y S)).erase q.pair.fst).erase q.pair.snd)
    (hempty : MinPrimarySets G X Y q = ∅) :
    DistrictEdge G X Y (AdjustVLT G X Y) q.pair.fst q.pair.snd := by
  set Z := AdjustVLT G X Y
  set Sbar := insert X (insert Y S)
  set Zbar := insert X (insert Y Z)
  have hSbar_sub : Sbar ⊆ Zbar :=
    Finset.insert_subset_insert X (Finset.insert_subset_insert Y hSZ)
  refine ⟨hSbar_sub h1, hSbar_sub h2, ne_of_lt q.pair.hlt, ?_⟩
  by_contra hnoarc
  set C₀ := Z \ Sbar
  have hC₀_adm : IsAdmissibleBlocker G X Y q C₀ := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hbad
      rw [Finset.mem_sdiff] at hv
      simp only [Finset.mem_insert, Finset.mem_union] at hbad
      rcases hbad with rfl | rfl | hT | hdesc
      · exact hv.2 h1
      · exact hv.2 h2
      · rw [hcond] at hT
        exact hv.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT))
      · exact (Finset.mem_filter.mp hv.1).2.2 (Finset.mem_filter.mp hdesc).2
    · have hunion : q.cond ∪ C₀ = (Zbar.erase q.pair.fst).erase q.pair.snd := by
        ext v
        rw [hcond]
        simp only [Finset.mem_union, Finset.mem_erase, C₀, Finset.mem_sdiff]
        constructor
        · rintro (⟨h2', h1', hmem⟩ | ⟨hvZ, hnot⟩)
          · exact ⟨h2', h1', hSbar_sub hmem⟩
          · refine ⟨?_, ?_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvZ)⟩
            · intro hv2; subst hv2; exact hnot h2
            · intro hv1; subst hv1; exact hnot h1
        · rintro ⟨h2', h1', hmem⟩
          by_cases hvs : v ∈ Sbar
          · exact Or.inl ⟨h2', h1', hvs⟩
          · simp only [Zbar, Finset.mem_insert] at hmem
            rcases hmem with hvX | hvY | hvZ
            · subst hvX; exact absurd (Finset.mem_insert_self v _) hvs
            · subst hvY; exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) hvs
            · exact Or.inr ⟨hvZ, hvs⟩
      rw [hunion]
      exact hnoarc
  rcases exists_minPrimary_of_admissible G X Y hC₀_adm with ⟨C, hC, _⟩
  rw [hempty] at hC
  exact Finset.notMem_empty C hC

/-! ### Oracle Modes, Outcomes, Deterministic Protocols, and Lemma L2.5 (`closureTree`) -/

/-- The two oracle answer alphabets unified in one parameter:
  - `singleSet` (Interp. A): `Option (Finset (Fin n))` (single minimal primary set or `none`)
  - `familySet` (Interp. B): `Finset (Finset (Fin n))` (full family `L*(q)`) -/
inductive OracleMode
  | singleSet
  | familySet
  deriving DecidableEq

/-- Answer alphabet for a given oracle mode. -/
abbrev Answer (n : ℕ) : OracleMode → Type
  | .singleSet => Option (Finset (Fin n))
  | .familySet => Finset (Finset (Fin n))

instance (n : ℕ) (mode : OracleMode) : Fintype (Answer n mode) := by
  cases mode <;> infer_instance

instance (n : ℕ) (mode : OracleMode) : DecidableEq (Answer n mode) := by
  cases mode <;> infer_instance

instance (n : ℕ) (mode : OracleMode) : Inhabited (Answer n mode) := by
  cases mode
  · exact ⟨none⟩
  · exact ⟨∅⟩

/-- Valid deterministic primary-set oracle for DAG `G` under `mode`. -/
def IsValidOracle (mode : OracleMode) {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n)
    (O : Query n → Answer n mode) : Prop :=
  match mode with
  | .singleSet =>
    ∀ q : Query n, match O q with
      | none => MinPrimarySets G X Y q = ∅
      | some C => C ∈ MinPrimarySets G X Y q
  | .familySet =>
    ∀ q : Query n, O q = MinPrimarySets G X Y q

/-- Canonical extraction from either oracle alphabet to `Option (Finset (Fin n))`. -/
noncomputable def extractPrimary {n : ℕ} (mode : OracleMode) :
    Answer n mode → Option (Finset (Fin n)) :=
  match mode with
  | .singleSet => id
  | .familySet => fun L => if h : L.Nonempty then some h.choose else none

lemma extractPrimary_valid {n m : ℕ} (mode : OracleMode) (G : CausalDAG n m) (X Y : Fin n)
    {O : Query n → Answer n mode} (hO : IsValidOracle mode G X Y O) (q : Query n) :
    match extractPrimary mode (O q) with
    | none => MinPrimarySets G X Y q = ∅
    | some C => C ∈ MinPrimarySets G X Y q := by
  cases mode with
  | singleSet => exact hO q
  | familySet =>
    dsimp [extractPrimary]
    rw [hO q]
    split_ifs with hne
    · exact hne.choose_spec
    · exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Output type of a confounder-selection procedure: `some S` (`S ⊆ V \ {X, Y}`) or `none` (`⊥`). -/
abbrev Output (n : ℕ) := Option (Finset (Fin n))

/-- Intended soundness-and-completeness correctness event. -/
def Correct {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n) (out : Output n) : Prop :=
  ((∃ S : Finset (Fin n), IsValidAdjSet G X Y S) ∧
    ∃ S : Finset (Fin n), IsValidAdjSet G X Y S ∧ out = some S) ∨
  ((¬ ∃ S : Finset (Fin n), IsValidAdjSet G X Y S) ∧ out = none)

/-- Literal biconditional event from the verbatim SolveAll statement (documented in Prop E1). -/
def LiteralCorrect {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n) (out : Output n) : Prop :=
  (∃ S : Finset (Fin n), IsValidAdjSet G X Y S ∧ out = some S) ↔
  (∃ S : Finset (Fin n), IsValidAdjSet G X Y S)

/-- Non-indexed deterministic adaptive query decision tree. -/
inductive DetProtocol (Q Ans Out : Type*) where
  | halt (out : Out) : DetProtocol Q Ans Out
  | ask (q : Q) (cont : Ans → DetProtocol Q Ans Out) : DetProtocol Q Ans Out

namespace DetProtocol

/-- Budget predicate: uses at most `b` queries along every branch. -/
def UsesAtMost {Q Ans Out : Type*} : ℕ → DetProtocol Q Ans Out → Prop
  | _, .halt _ => True
  | 0, .ask _ _ => False
  | b + 1, .ask _ cont => ∀ a, UsesAtMost b (cont a)

lemma usesAtMost_mono {Q Ans Out : Type*} {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    {P : DetProtocol Q Ans Out} → P.UsesAtMost b₁ → P.UsesAtMost b₂
  | .halt _, _ => by cases b₂ <;> trivial
  | .ask _ cont, h => by
    cases b₁ with
    | zero => exact False.elim h
    | succ b₁' =>
      cases b₂ with
      | zero => omega
      | succ b₂' => exact fun a => usesAtMost_mono (Nat.le_of_succ_le_succ hb) (h a)

/-- Noiseless deterministic evaluation against an oracle `O`. -/
def evalDet {Q Ans Out : Type*} (O : Q → Ans) : DetProtocol Q Ans Out → Out
  | .halt out => out
  | .ask q cont => evalDet O (cont (O q))

end DetProtocol

/-- Undirected edge relation induced by a finset `By : Finset (Pair n)`. -/
def ByEdge {n : ℕ} (By : Finset (Pair n)) (u v : Fin n) : Prop :=
  ∃ p ∈ By, (p.fst = u ∧ p.snd = v) ∨ (p.fst = v ∧ p.snd = u)

/-- BFS-free monotone lattice closure decision tree (Lemma L2.5). -/
noncomputable def closureTreeAux {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    ℕ → Finset (Fin n) → Finset (Pair n) → Finset (Pair n) →
    DetProtocol (Query n) (Answer n mode) (Output n)
  | 0, S, _, By =>
      .halt (if Reaches (ByEdge By) X Y then none else some S)
  | d + 1, S, Bn, By =>
      let Sbar := insert X (insert Y S)
      let U := Finset.univ.filter (fun p : Pair n =>
        p.fst ∈ Sbar ∧ p.snd ∈ Sbar ∧ p ∉ Bn ∧ p ∉ By)
      if hU : U.Nonempty then
        let p := hU.choose
        let q : Query n :=
          ⟨p, (Sbar.erase p.fst).erase p.snd,
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
            fun h => (Finset.mem_erase.mp h).1 rfl⟩
        .ask q (fun r =>
          match extractPrimary mode r with
          | none => closureTreeAux mode X Y d S Bn (insert p By)
          | some C => closureTreeAux mode X Y d (S ∪ ((C.erase X).erase Y)) (insert p Bn) By)
      else
        .halt (if Reaches (ByEdge By) X Y then none else some S)

lemma closureTreeAux_usesAtMost {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    ∀ (d : ℕ) (S : Finset (Fin n)) (Bn By : Finset (Pair n)),
      (closureTreeAux mode X Y d S Bn By).UsesAtMost d := by
  intro d
  induction d with
  | zero => intro S Bn By; trivial
  | succ d ih =>
    intro S Bn By
    dsimp [closureTreeAux]
    by_cases hU : (Finset.univ.filter (fun p : Pair n =>
        p.fst ∈ insert X (insert Y S) ∧ p.snd ∈ insert X (insert Y S) ∧ p ∉ Bn ∧ p ∉ By)).Nonempty
    · rw [dif_pos hU]
      intro r
      dsimp only
      cases extractPrimary mode r
      · exact ih _ _ _
      · exact ih _ _ _
    · rw [dif_neg hU]
      trivial

/-- Canonical noiseless `≤ C(n, 2)` closure tree `T_cl`. -/
noncomputable def closureTree {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    DetProtocol (Query n) (Answer n mode) (Output n) :=
  closureTreeAux mode X Y (n.choose 2) ∅ ∅ ∅

lemma closureTree_usesAtMost {n : ℕ} (mode : OracleMode) (X Y : Fin n) :
    (closureTree mode X Y).UsesAtMost (n.choose 2) :=
  closureTreeAux_usesAtMost mode X Y (n.choose 2) ∅ ∅ ∅

/-- Lemma L2.5: Soundness & completeness of `closureTree` under `Y ∉ an(X)` for both oracle modes. -/
lemma closureTree_correct {n m : ℕ} (mode : OracleMode) (G : CausalDAG n m)
    {X Y : Fin n} (hXY : X ≠ Y) (hnoYX : ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X))
    {O : Query n → Answer n mode} (hO : IsValidOracle mode G X Y O) :
    Correct G X Y ((closureTree mode X Y).evalDet O) := by
  set Z := AdjustVLT G X Y
  have hZ_ndesc : ∀ v ∈ Z, v ∉ descXY G X Y := by
    intro v hv hd
    exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hd).2
  -- Prove invariant preservation by induction on `d`
  suffices ∀ (d : ℕ) (S : Finset (Fin n)) (Bn By : Finset (Pair n)),
      (Finset.univ \ (Bn ∪ By)).card ≤ d →
      S ⊆ Z →
      (∀ p ∈ Bn ∪ By, p.fst ∈ insert X (insert Y S) ∧ p.snd ∈ insert X (insert Y S)) →
      (∀ p ∈ Bn, ¬ HasConfoundingArc G p.fst p.snd (((insert X (insert Y S)).erase p.fst).erase p.snd)) →
      (∀ p ∈ By, DistrictEdge G X Y Z p.fst p.snd) →
      Correct G X Y ((closureTreeAux mode X Y d S Bn By).evalDet O) by
    apply this (n.choose 2) ∅ ∅ ∅
    · simp [card_pair]
    · exact Finset.empty_subset _
    · intro p hp; simp at hp
    · intro p hp; simp at hp
    · intro p hp; simp at hp
  -- Helper for terminal state when `U = ∅`
  have hterm : ∀ (S : Finset (Fin n)) (Bn By : Finset (Pair n)),
      (∀ p : Pair n, p.fst ∈ insert X (insert Y S) → p.snd ∈ insert X (insert Y S) → p ∈ Bn ∨ p ∈ By) →
      S ⊆ Z →
      (∀ p ∈ Bn, ¬ HasConfoundingArc G p.fst p.snd (((insert X (insert Y S)).erase p.fst).erase p.snd)) →
      (∀ p ∈ By, DistrictEdge G X Y Z p.fst p.snd) →
      Correct G X Y (if Reaches (ByEdge By) X Y then none else some S) := by
    intro S Bn By hcov hSZ hBn hBy
    split_ifs with hreach
    · right
      refine ⟨?_, rfl⟩
      rw [adjustVLT_complete G hXY hnoYX, district_criterion G hXY hnoYX hZ_ndesc, not_not]
      refine Relation.ReflTransGen.mono ?_ hreach
      intro u v ⟨p, hp, hcase⟩
      have hde := hBy p hp
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hde
      · refine ⟨hde.2.1, hde.1, hde.2.2.1.symm, ?_⟩
        rw [hasConfoundingArc_symm, Finset.erase_right_comm]
        exact hde.2.2.2
    · left
      have hS_valid : IsValidAdjSet G X Y S := by
        rw [district_criterion G hXY hnoYX (fun v hv => hZ_ndesc v (hSZ hv))]
        intro hreachS
        apply hreach
        refine Relation.ReflTransGen.mono ?_ hreachS
        intro u v ⟨hu, hv, huv, harc⟩
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · set p : Pair n := ⟨u, v, hlt⟩
          rcases hcov p hu hv with hpBn | hpBy
          · exact absurd harc (hBn p hpBn)
          · exact ⟨p, hpBy, Or.inl ⟨rfl, rfl⟩⟩
        · set p : Pair n := ⟨v, u, hgt⟩
          have harc' : HasConfoundingArc G v u (((insert X (insert Y S)).erase v).erase u) := by
            rw [hasConfoundingArc_symm, Finset.erase_right_comm]
            exact harc
          rcases hcov p hv hu with hpBn | hpBy
          · exact absurd harc' (hBn p hpBn)
          · exact ⟨p, hpBy, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨⟨S, hS_valid⟩, ⟨S, hS_valid, rfl⟩⟩
  intro d
  induction d with
  | zero =>
    intro S Bn By hcard hSZ hI2 hBn hBy
    dsimp [closureTreeAux, DetProtocol.evalDet]
    apply hterm S Bn By _ hSZ hBn hBy
    intro p _ _
    have hempty : Finset.univ \ (Bn ∪ By) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hmem : p ∈ Bn ∪ By := by
      by_contra hnot
      have : p ∈ Finset.univ \ (Bn ∪ By) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hnot⟩
      rw [hempty] at this
      exact Finset.notMem_empty p this
    exact Finset.mem_union.mp hmem
  | succ d ih =>
    intro S Bn By hcard hSZ hI2 hBn hBy
    dsimp [closureTreeAux]
    set Sbar := insert X (insert Y S)
    set U := Finset.univ.filter (fun p : Pair n => p.fst ∈ Sbar ∧ p.snd ∈ Sbar ∧ p ∉ Bn ∧ p ∉ By)
    by_cases hU : U.Nonempty
    · rw [dif_pos hU]
      dsimp [DetProtocol.evalDet]
      set p := hU.choose
      have hpU : p ∈ U := hU.choose_spec
      have hp_props := (Finset.mem_filter.mp hpU).2
      have hp1 : p.fst ∈ Sbar := hp_props.1
      have hp2 : p.snd ∈ Sbar := hp_props.2.1
      have hpBn : p ∉ Bn := hp_props.2.2.1
      have hpBy : p ∉ By := hp_props.2.2.2
      set q : Query n :=
        ⟨p, (Sbar.erase p.fst).erase p.snd,
          fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
          fun h => (Finset.mem_erase.mp h).1 rfl⟩
      have hextr := extractPrimary_valid mode G X Y hO q
      cases hr : extractPrimary mode (O q) with
      | none =>
        rw [hr] at hextr
        have hde : DistrictEdge G X Y Z p.fst p.snd :=
          repaired_primary_empty_imp_district_Z G X Y hSZ hp1 hp2 rfl hextr
        apply ih S Bn (insert p By) _ hSZ _ hBn _
        · have hp_in : p ∈ Finset.univ \ (Bn ∪ By) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpBn, hpBy]⟩
          have heq : Finset.univ \ (Bn ∪ insert p By) = (Finset.univ \ (Bn ∪ By)).erase p := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase]
          rw [heq, Finset.card_erase_of_mem hp_in]
          omega
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert] at hx
          rcases hx with hxBn | rfl | hxBy
          · exact hI2 x (Finset.mem_union_left _ hxBn)
          · exact ⟨hp1, hp2⟩
          · exact hI2 x (Finset.mem_union_right _ hxBy)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxBy
          · exact hde
          · exact hBy x hxBy
      | some C =>
        rw [hr] at hextr
        have hCZ : C ⊆ Z := repaired_primary_subset_Z G X Y hSZ hp1 hp2 hextr
        set C' := (C.erase X).erase Y
        have hC'Z : C' ⊆ Z := fun v hv => hCZ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
        have hS'Z : S ∪ C' ⊆ Z := Finset.union_subset hSZ hC'Z
        have hC_eq_C' : C' = C := by
          ext v
          simp only [C', Finset.mem_erase]
          constructor
          · exact fun h => h.2.2
          · intro hv
            refine ⟨?_, ?_, hv⟩
            · intro hvY; subst hvY; exact hZ_ndesc v (hCZ hv) ((mem_descXY G X v).mpr (Or.inr Relation.ReflTransGen.refl))
            · intro hvX; subst hvX; exact hZ_ndesc v (hCZ hv) ((mem_descXY G v Y).mpr (Or.inl Relation.ReflTransGen.refl))
        have hSbar_sub : Sbar ⊆ insert X (insert Y (S ∪ C')) :=
          Finset.insert_subset_insert X (Finset.insert_subset_insert Y Finset.subset_union_left)
        apply ih (S ∪ C') (insert p Bn) By _ hS'Z _ _ hBy
        · have hp_in : p ∈ Finset.univ \ (Bn ∪ By) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, by simp [hpBn, hpBy]⟩
          have heq : Finset.univ \ (insert p Bn ∪ By) = (Finset.univ \ (Bn ∪ By)).erase p := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_erase]
          rw [heq, Finset.card_erase_of_mem hp_in]
          omega
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert] at hx
          rcases hx with (rfl | hxBn) | hxBy
          · exact ⟨hSbar_sub hp1, hSbar_sub hp2⟩
          · exact ⟨hSbar_sub (hI2 x (Finset.mem_union_left _ hxBn)).1,
                   hSbar_sub (hI2 x (Finset.mem_union_left _ hxBn)).2⟩
          · exact ⟨hSbar_sub (hI2 x (Finset.mem_union_right _ hxBy)).1,
                   hSbar_sub (hI2 x (Finset.mem_union_right _ hxBy)).2⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxBn
          · have hblock := ((mem_minPrimarySets G X Y).mp hextr).1
            have hunion : q.cond ∪ C = ((insert X (insert Y (S ∪ C'))).erase p.fst).erase p.snd := by
              ext v
              rw [hC_eq_C']
              simp only [q, Sbar, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro (⟨h2', h1', hmem⟩ | hvC)
                · exact ⟨h2', h1', by rcases hmem with rfl | rfl | hS <;> tauto⟩
                · refine ⟨?_, ?_, Or.inr (Or.inr (Or.inr hvC))⟩
                  · rintro rfl
                    exact Finset.disjoint_left.mp hblock.1 hvC (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · rintro rfl
                    exact Finset.disjoint_left.mp hblock.1 hvC (Finset.mem_insert_self _ _)
              · rintro ⟨h2', h1', hmem⟩
                rcases hmem with rfl | rfl | hS | hvC
                · exact Or.inl ⟨h2', h1', Or.inl rfl⟩
                · exact Or.inl ⟨h2', h1', Or.inr (Or.inl rfl)⟩
                · exact Or.inl ⟨h2', h1', Or.inr (Or.inr hS)⟩
                · exact Or.inr hvC
            rw [← hunion]
            exact hblock.2
          · intro harc
            apply hBn x hxBn
            exact hasConfoundingArc_mono G
              (Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hSbar_sub)) harc
    · rw [dif_neg hU]
      dsimp [DetProtocol.evalDet]
      apply hterm S Bn By _ hSZ hBn hBy
      intro p hp1 hp2
      by_contra hnot
      push_neg at hnot
      exact hU ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1, hp2, hnot.1, hnot.2⟩⟩

end GraphicalClosure

/-!
## Section 3: Finite-Tree Interactive Protocols, Adaptive Noise, & Upper Bound
-/

section NoisyProtocols

/-- Finite probability mass function on a `Fintype`. -/
structure PMF_fin (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace PMF_fin

lemma prob_le_one {α : Type*} [Fintype α] (p : PMF_fin α) (a : α) : p.prob a ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ a)

lemma sum_ne_eq_one_sub {α : Type*} [Fintype α] [DecidableEq α] (p : PMF_fin α) (a₀ : α) :
    (∑ a : α, if a ≠ a₀ then p.prob a else 0) = 1 - p.prob a₀ := by
  have hsplit : ∑ a : α, p.prob a =
      (∑ a : α, if a = a₀ then p.prob a else 0) + (∑ a : α, if a ≠ a₀ then p.prob a else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a = a₀ <;> simp [h]
  have h1 : (∑ a : α, if a = a₀ then p.prob a else 0) = p.prob a₀ := by simp
  linarith [p.sum_eq_one]

/-- Point mass at `a₀`. -/
noncomputable def dirac {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : PMF_fin α where
  prob a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Two-point distribution putting mass `p` on `a` and `1 - p` on `b` (`a ≠ b`). -/
noncomputable def twoPoint {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF_fin α where
  prob x := if x = a then p else if x = b then 1 - p else 0
  nonneg x := by split_ifs <;> linarith
  sum_eq_one := by
    have hsum : (∑ x : α, (if x = a then p else if x = b then 1 - p else 0)) =
        (∑ x : α, if x = a then p else 0) + (∑ x : α, if x = b then 1 - p else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxa : x = a
      · subst hxa; simp [hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hab.symm]
        · simp [hxa, hxb]
    rw [hsum]; simp

/-- Uniform distribution on a nonempty `Fintype`. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF_fin α where
  prob _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

end PMF_fin

/-- Randomized budget-`B` interactive protocol (finite convex combination of deterministic trees). -/
structure RandProtocol (Q Ans Out : Type*) (B : ℕ) where
  numCoins : ℕ
  hCoins : 0 < numCoins
  weights : PMF_fin (Fin numCoins)
  tree : Fin numCoins → DetProtocol Q Ans Out
  hBudget : ∀ i, (tree i).UsesAtMost B

/-- Lift a deterministic protocol using `≤ B` queries into a `RandProtocol`. -/
noncomputable def RandProtocol.ofDet {Q Ans Out : Type*} {B : ℕ}
    (P : DetProtocol Q Ans Out) (hB : P.UsesAtMost B) : RandProtocol Q Ans Out B where
  numCoins := 1
  hCoins := Nat.zero_lt_one
  weights := PMF_fin.dirac ⟨0, Nat.zero_lt_one⟩
  tree _ := P
  hBudget _ := hB

/-- Adaptive noise kernel: conditioned on full interaction history `H_{t-1}` and query `q_t`,
outputs a finite distribution over responses `Ans`. -/
abbrev NoiseKernel (Q Ans : Type*) [Fintype Ans] := List (Q × Ans) → Q → PMF_fin Ans

/-- Memoryless noise kernel from a fixed per-query channel `K`. -/
def memNoise {Q Ans : Type*} [Fintype Ans] (K : Q → PMF_fin Ans) : NoiseKernel Q Ans :=
  fun _ q => K q

/-- Exact probability that deterministic tree `P` outputs an element satisfying `E`,
starting from interaction history `hist` under adaptive noise kernel `N`. -/
noncomputable def evalProbAt {Q Ans Out : Type*} [Fintype Ans]
    (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans)
    (E : Out → Prop) : ℝ :=
  match P with
  | .halt out => if E out then 1 else 0
  | .ask q cont => ∑ a : Ans, (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N E

/-- Exact evaluation probability of deterministic tree `P` starting from empty history. -/
noncomputable def evalProb {Q Ans Out : Type*} [Fintype Ans]
    (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) : ℝ :=
  evalProbAt [] P N E

/-- Exact evaluation probability of randomized protocol `π` under adaptive noise kernel `N`. -/
noncomputable def evalRand {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out → Prop) : ℝ :=
  ∑ i : Fin π.numCoins, π.weights.prob i * evalProb (π.tree i) N E

@[simp] lemma evalRand_ofDet {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (P : DetProtocol Q Ans Out) (hB : P.UsesAtMost B) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalRand (RandProtocol.ofDet P hB) N E = evalProb P N E := by
  unfold evalRand RandProtocol.ofDet
  simp [PMF_fin.dirac]

/-- Metric distance constraint `d(a, b) ≤ δ` under Interp. A (`singleSet`) and Interp. B (`familySet`). -/
def WithinDist {n : ℕ} (mode : OracleMode) : Answer n mode → Answer n mode → ℝ → Prop :=
  match mode with
  | .singleSet => fun a b δ =>
      match a, b with
      | none, none => 0 ≤ δ
      | some C₁, some C₂ => ((symmDiff C₁ C₂).card : ℝ) ≤ δ
      | _, _ => False
  | .familySet => fun L₁ L₂ δ => ((symmDiff L₁ L₂).card : ℝ) ≤ δ

/-- Model (i): `Pr(P_hat_t ≠ P_t* | H_{t-1}) ≤ ε` for every history and query. -/
def ObeysModel1 {Q Ans : Type*} [Fintype Ans] (O : Q → Ans) (ε : ℝ) (N : NoiseKernel Q Ans) : Prop :=
  ∀ hist q, 1 - (N hist q).prob (O q) ≤ ε

/-- Model (ii-prob): `Pr(d(P_hat_t, P_t*) > δ | H_{t-1}) ≤ ε` for every history and query. -/
def ObeysModel2Prob {n : ℕ} (mode : OracleMode) (O : Query n → Answer n mode) (δ ε : ℝ)
    (N : NoiseKernel (Query n) (Answer n mode)) : Prop :=
  ∀ hist q, (∑ a : Answer n mode, if ¬ WithinDist mode a (O q) δ then (N hist q).prob a else 0) ≤ ε

/-- Model (ii-det): deterministic set-error bound `d(P_hat_t, P_t*) ≤ δ` a.s. (i.e., `ε = 0`). -/
def ObeysModel2Det {n : ℕ} (mode : OracleMode) (O : Query n → Answer n mode) (δ : ℝ)
    (N : NoiseKernel (Query n) (Answer n mode)) : Prop :=
  ObeysModel2Prob mode O δ 0 N

/-- Uniform `(1 - η)`-achievability with budget `B` under Model (i) (for fixed `n`, `X ≠ Y`, `Y ∉ an(X)`). -/
def AchievableModel1 (mode : OracleMode) (n : ℕ) (X Y : Fin n) (ε η : ℝ) (B : ℕ) : Prop :=
  ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
    ∀ (m : ℕ) (G : CausalDAG n m), ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X) →
      ∀ O : Query n → Answer n mode, IsValidOracle mode G X Y O →
        ∀ N : NoiseKernel (Query n) (Answer n mode), ObeysModel1 O ε N →
          1 - η ≤ evalRand π N (Correct G X Y)

/-- Uniform `(1 - η)`-achievability with budget `B` under Model (ii-det). -/
def AchievableModel2Det (mode : OracleMode) (n : ℕ) (X Y : Fin n) (δ η : ℝ) (B : ℕ) : Prop :=
  ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
    ∀ (m : ℕ) (G : CausalDAG n m), ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X) →
      ∀ O : Query n → Answer n mode, IsValidOracle mode G X Y O →
        ∀ N : NoiseKernel (Query n) (Answer n mode), ObeysModel2Det mode O δ N →
          1 - η ≤ evalRand π N (Correct G X Y)

/-- Uniform `(1 - η)`-achievability with budget `B` under Model (ii-prob). -/
def AchievableModel2Prob (mode : OracleMode) (n : ℕ) (X Y : Fin n) (δ ε η : ℝ) (B : ℕ) : Prop :=
  ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
    ∀ (m : ℕ) (G : CausalDAG n m), ¬ Reaches G.edge (Sum.inl Y) (Sum.inl X) →
      ∀ O : Query n → Answer n mode, IsValidOracle mode G X Y O →
        ∀ N : NoiseKernel (Query n) (Answer n mode), ObeysModel2Prob mode O δ ε N →
          1 - η ≤ evalRand π N (Correct G X Y)

/-! ### Lemma L3.1: Basic probability properties and pigeonhole indistinguishability. -/
section EvalProbBasic

variable {Q Ans Out : Type*} [Fintype Ans]

lemma evalProbAt_nonneg (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) (E : Out → Prop) : 0 ≤ evalProbAt hist P N E := by
  induction P generalizing hist with
  | halt out => unfold evalProbAt; split_ifs <;> norm_num
  | ask q cont ih =>
    unfold evalProbAt
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg ((N hist q).nonneg a) (ih a ((q, a) :: hist))

lemma evalProbAt_le_one (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) (E : Out → Prop) : evalProbAt hist P N E ≤ 1 := by
  induction P generalizing hist with
  | halt out => unfold evalProbAt; split_ifs <;> norm_num
  | ask q cont ih =>
    unfold evalProbAt
    calc ∑ a : Ans, (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N E
        ≤ ∑ a : Ans, (N hist q).prob a * 1 := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((N hist q).nonneg a)
      _ = 1 := by simp [(N hist q).sum_eq_one]

lemma evalProbAt_add_compl (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalProbAt hist P N E + evalProbAt hist P N (fun x => ¬ E x) = 1 := by
  induction P generalizing hist with
  | halt out => unfold evalProbAt; by_cases h : E out <;> simp [h]
  | ask q cont ih =>
    unfold evalProbAt
    rw [← Finset.sum_add_distrib]
    calc ∑ a : Ans, ((N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N E +
            (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N (fun x => ¬ E x))
        = ∑ a : Ans, (N hist q).prob a * 1 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← mul_add, ih a ((q, a) :: hist)]
      _ = 1 := by simp [(N hist q).sum_eq_one]

lemma evalProbAt_mono (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out)
    (N : NoiseKernel Q Ans) {E₁ E₂ : Out → Prop} (h : ∀ x, E₁ x → E₂ x) :
    evalProbAt hist P N E₁ ≤ evalProbAt hist P N E₂ := by
  induction P generalizing hist with
  | halt out =>
    unfold evalProbAt
    by_cases h1 : E₁ out
    · simp [h1, h out h1]
    · simp only [h1, ite_false]; split_ifs <;> norm_num
  | ask q cont ih =>
    unfold evalProbAt
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((N hist q).nonneg a)

lemma evalProb_nonneg (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    0 ≤ evalProb P N E := evalProbAt_nonneg [] P N E

lemma evalProb_le_one (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalProb P N E ≤ 1 := evalProbAt_le_one [] P N E

lemma evalProb_add_compl (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalProb P N E + evalProb P N (fun x => ¬ E x) = 1 := evalProbAt_add_compl [] P N E

lemma evalProb_mono (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans)
    {E₁ E₂ : Out → Prop} (h : ∀ x, E₁ x → E₂ x) :
    evalProb P N E₁ ≤ evalProb P N E₂ := evalProbAt_mono [] P N h

lemma evalRand_nonneg {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    0 ≤ evalRand π N E :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (π.weights.nonneg i) (evalProb_nonneg _ _ _))

lemma evalRand_le_one {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalRand π N E ≤ 1 := by
  unfold evalRand
  calc ∑ i : Fin π.numCoins, π.weights.prob i * evalProb (π.tree i) N E
      ≤ ∑ i : Fin π.numCoins, π.weights.prob i * 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (evalProb_le_one _ _ _) (π.weights.nonneg i)
    _ = 1 := by simp [π.weights.sum_eq_one]

lemma evalRand_add_compl {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out → Prop) :
    evalRand π N E + evalRand π N (fun x => ¬ E x) = 1 := by
  unfold evalRand
  rw [← Finset.sum_add_distrib]
  calc ∑ i : Fin π.numCoins, (π.weights.prob i * evalProb (π.tree i) N E +
          π.weights.prob i * evalProb (π.tree i) N (fun x => ¬ E x))
      = ∑ i : Fin π.numCoins, π.weights.prob i * 1 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, evalProb_add_compl]
    _ = 1 := by simp [π.weights.sum_eq_one]

lemma evalRand_mono {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans)
    {E₁ E₂ : Out → Prop} (h : ∀ x, E₁ x → E₂ x) :
    evalRand π N E₁ ≤ evalRand π N E₂ :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (evalProb_mono _ _ h) (π.weights.nonneg i))

lemma disjoint_evalProbAt_sum_le_one {ι : Type*} (s : Finset ι) (E : ι → Out → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out))
    (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) :
    ∑ i ∈ s, evalProbAt hist P N (E i) ≤ 1 := by
  induction P generalizing hist with
  | halt out =>
    unfold evalProbAt
    by_cases hex : ∃ i ∈ s, E i out
    · rcases hex with ⟨i₀, hi₀, hE₀⟩
      have hsum : ∑ i ∈ s, (if E i out then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hE₀]
        · intro i hi hne
          have hnot : ¬ E i out := fun hEi => hdisj i hi i₀ hi₀ hne out ⟨hEi, hE₀⟩
          simp [hnot]
        · intro h; exact absurd hi₀ h
      linarith
    · push_neg at hex
      have hsum : ∑ i ∈ s, (if E i out then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [hex i hi])
      linarith
  | ask q cont ih =>
    unfold evalProbAt
    rw [Finset.sum_comm]
    calc ∑ a : Ans, ∑ i ∈ s, (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N (E i)
        = ∑ a : Ans, (N hist q).prob a * ∑ i ∈ s, evalProbAt ((q, a) :: hist) (cont a) N (E i) := by
          apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
      _ ≤ ∑ a : Ans, (N hist q).prob a * 1 := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((N hist q).nonneg a)
      _ = 1 := by simp [(N hist q).sum_eq_one]

lemma disjoint_evalRand_sum_le_one {ι : Type*} {B : ℕ} (s : Finset ι) (E : ι → Out → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out))
    (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) :
    ∑ i ∈ s, evalRand π N (E i) ≤ 1 := by
  unfold evalRand
  rw [Finset.sum_comm]
  calc ∑ c : Fin π.numCoins, ∑ i ∈ s, π.weights.prob c * evalProb (π.tree c) N (E i)
      = ∑ c : Fin π.numCoins, π.weights.prob c * ∑ i ∈ s, evalProb (π.tree c) N (E i) := by
        apply Finset.sum_congr rfl; intro c _; rw [← Finset.mul_sum]
    _ ≤ ∑ c : Fin π.numCoins, π.weights.prob c * 1 := by
        apply Finset.sum_le_sum; intro c _
        exact mul_le_mul_of_nonneg_left (disjoint_evalProbAt_sum_le_one s E hdisj [] _ N) (π.weights.nonneg c)
    _ = 1 := by simp [π.weights.sum_eq_one]

/-- Lemma L3.1(3): Pigeonhole lower bound from `M` pairwise-disjoint winning events sharing one kernel. -/
lemma pigeonhole_lower_bound {ι : Type*} {B : ℕ} (s : Finset ι) (hne : s.Nonempty)
    (E : ι → Out → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out))
    (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) {η : ℝ}
    (hwin : ∀ i ∈ s, 1 - η ≤ evalRand π N (E i)) :
    1 - (s.card : ℝ)⁻¹ ≤ η := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hsum : (s.card : ℝ) * (1 - η) ≤ 1 := by
    calc (s.card : ℝ) * (1 - η)
        = ∑ _i ∈ s, (1 - η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, evalRand π N (E i) := Finset.sum_le_sum hwin
      _ ≤ 1 := disjoint_evalRand_sum_le_one s E hdisj π N
  have hle : 1 - η ≤ (s.card : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀' hcard_pos]
    linarith
  linarith

end EvalProbBasic

/-! ### Lemma L3.2: Binomial tail `F_ε(r, s)` and division-free majority tail bound. -/
section BinomialTail

noncomputable def binomTail (ε : ℝ) (r : ℕ) (s : ℤ) : ℝ :=
  if s ≤ 0 then 1
  else if (r : ℤ) < s then 0
  else ∑ i ∈ Finset.Icc s.toNat r, (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)

lemma binomTail_mono {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℕ) (s : ℤ) :
    binomTail ε r s ≤ binomTail ε r (s - 1) := by
  unfold binomTail
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hfull : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i) = 1 := by
    have hb := add_pow ε (1 - ε) r
    rw [show ε + (1 - ε) = 1 by ring, one_pow] at hb
    calc ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)
        = ∑ m ∈ Finset.range (r + 1), ε ^ m * (1 - ε) ^ (r - m) * (r.choose m : ℝ) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = 1 := hb.symm
  by_cases hs0 : s ≤ 0
  · have hs1 : s - 1 ≤ 0 := by omega
    simp [hs0, hs1]
  · by_cases hs1 : s - 1 ≤ 0
    · have hseq : s = 1 := by omega
      subst hseq
      simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ite_false, show (1 : ℤ) - 1 ≤ 0 by omega, ite_true]
      split_ifs with hr
      · norm_num
      · have hsub : Finset.Icc (1 : ℕ) r ⊆ Finset.range (r + 1) := by
          intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
        calc ∑ i ∈ Finset.Icc 1 r, (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)
            ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          _ = 1 := hfull
    · simp only [hs0, hs1, ite_false]
      by_cases hrs : (r : ℤ) < s
      · rw [if_pos hrs]
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg (fun i _ => by positivity)
      · have hrs1 : ¬ ((r : ℤ) < s - 1) := by omega
        rw [if_neg hrs, if_neg hrs1]
        have hsub : Finset.Icc s.toNat r ⊆ Finset.Icc (s - 1).toNat r := by
          intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)

lemma binomTail_pascal (ε : ℝ) (r : ℕ) (s : ℤ) :
    binomTail ε (r + 1) s = ε * binomTail ε r (s - 1) + (1 - ε) * binomTail ε r s := by
  unfold binomTail
  have hfull : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i) = 1 := by
    intro m
    have hb := add_pow ε (1 - ε) m
    rw [show ε + (1 - ε) = 1 by ring, one_pow] at hb
    calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i)
        = ∑ i ∈ Finset.range (m + 1), ε ^ i * (1 - ε) ^ (m - i) * (m.choose i : ℝ) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = 1 := hb.symm
  by_cases hs0 : s ≤ 0
  · have hs1 : s - 1 ≤ 0 := by omega
    simp [hs0, hs1]
  · by_cases hs1 : s - 1 ≤ 0
    · have hseq : s = 1 := by omega
      subst hseq
      simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ite_false, show (1 : ℤ) - 1 ≤ 0 by omega, ite_true,
        show ¬ (((r + 1 : ℕ) : ℤ) < 1) by omega]
      have hIcc_eq : ∀ m : ℕ, (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i)) =
          1 - (1 - ε) ^ m := by
        intro m
        have hsplit := hfull m
        rw [Finset.sum_range_succ'] at hsplit
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero] at hsplit
        have hshift : ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℝ) * ε ^ (k + 1) * (1 - ε) ^ (m - (k + 1))) =
            ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i) := by
          refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; dsimp; omega
          · intro a _ b _ h; dsimp at h; omega
          · intro i hi; rw [Finset.mem_coe, Finset.mem_Icc] at hi
            exact ⟨i - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro _ _; rfl
        linarith
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr1 : ¬ ((r : ℤ) < 1) := by omega
        rw [if_neg hr1]
        have h1 := hIcc_eq (r + 1)
        have h2 := hIcc_eq r
        simp only [Int.toNat_one]
        rw [h1, h2, pow_succ]
        ring
    · simp only [hs0, hs1, ite_false]
      by_cases hrs_gt : ((r + 1 : ℕ) : ℤ) < s
      · have h1 : (r : ℤ) < s - 1 := by omega
        have h2 : (r : ℤ) < s := by omega
        rw [if_pos hrs_gt, if_pos h1, if_pos h2]
        ring
      · by_cases hreq : s = (r + 1 : ℕ)
        · subst hreq
          simp only [show ¬ (((r + 1 : ℕ) : ℤ) < (r + 1 : ℕ)) by omega, ite_false,
            show (r : ℤ) < (r + 1 : ℕ) by omega, ite_true,
            show ¬ ((r : ℤ) < ((r + 1 : ℕ) : ℤ) - 1) by omega]
          have hto1 : ((r + 1 : ℕ) : ℤ).toNat = r + 1 := by omega
          have hto2 : (((r + 1 : ℕ) : ℤ) - 1).toNat = r := by omega
          rw [hto1, hto2, Finset.Icc_self, Finset.Icc_self]
          simp [pow_succ']
        · have h1 : ¬ ((r : ℤ) < s - 1) := by omega
          have h2 : ¬ ((r : ℤ) < s) := by omega
          rw [if_neg hrs_gt, if_neg h1, if_neg h2]
          set k := s.toNat
          have hk2 : 2 ≤ k := by omega
          have hkr : k ≤ r := by omega
          have hto1 : (s - 1).toNat = k - 1 := by omega
          rw [hto1]
          have hterm : ∀ i ∈ Finset.Icc k (r + 1),
              ((r + 1).choose i : ℝ) * ε ^ i * (1 - ε) ^ (r + 1 - i) =
              ε * ((r.choose (i - 1) : ℝ) * ε ^ (i - 1) * (1 - ε) ^ (r - (i - 1))) +
              (1 - ε) * ((r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)) := by
            intro i hi
            rw [Finset.mem_Icc] at hi
            have hi1 : i = (i - 1) + 1 := by omega
            have hch : (r + 1).choose i = r.choose (i - 1) + r.choose i := by
              conv_lhs => rw [hi1]
              rw [Nat.choose_succ_succ, show (i - 1).succ = i by omega]
            have hpow1 : ε ^ i = ε * ε ^ (i - 1) := by
              conv_lhs => rw [hi1]
              rw [pow_succ']
            have hsub1 : r + 1 - i = r - (i - 1) := by omega
            by_cases hir : i ≤ r
            · have hpow2 : (1 - ε) ^ (r + 1 - i) = (1 - ε) * (1 - ε) ^ (r - i) := by
                rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ']
              rw [hch, Nat.cast_add, add_mul, add_mul]
              have hpart1 : (r.choose (i - 1) : ℝ) * ε ^ i * (1 - ε) ^ (r + 1 - i) =
                  ε * ((r.choose (i - 1) : ℝ) * ε ^ (i - 1) * (1 - ε) ^ (r - (i - 1))) := by
                rw [hpow1, hsub1]; ring
              have hpart2 : (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r + 1 - i) =
                  (1 - ε) * ((r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)) := by
                rw [hpow2]; ring
              linarith
            · have hireq : i = r + 1 := by omega
              subst hireq
              simp [pow_succ']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          · congr 1
            refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_Icc] at hi ⊢; dsimp; omega
            · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
            · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
              exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), rfl⟩
            · intro _ _; rfl
          · congr 1
            have hsplit : Finset.Icc k (r + 1) = insert (r + 1) (Finset.Icc k r) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            simp

private lemma sum_Icc_choose_odd (k : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j = 4 ^ k := by
  have hfull := Nat.sum_range_choose (2 * k + 1)
  have hsplit : Finset.range (2 * k + 2) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) (2 * k + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hfull
  have hsymm : ∑ j ∈ Finset.range (k + 1), (2 * k + 1).choose j =
      ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j := by
    refine Finset.sum_nbij (fun j => 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; dsimp; omega
    · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp at h; omega
    · intro i hi; rw [Finset.mem_coe, Finset.mem_Icc] at hi
      exact ⟨2 * k + 1 - i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * k + 1)).symm
  rw [hsymm] at hfull
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  omega

/-- Lemma L3.2(3): Division-free 3-line binomial majority tail bound valid on `[0, 1/2]`. -/
lemma binomTail_maj_bound (k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) :
    binomTail ε (2 * k + 1) (k + 1) ≤ ε * (4 * ε * (1 - ε)) ^ k := by
  unfold binomTail
  rw [if_neg (by omega), if_neg (by omega)]
  have hcast : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [hcast]
  have hterm : ∀ j ∈ Finset.Icc (k + 1) (2 * k + 1),
      ((2 * k + 1).choose j : ℝ) * ε ^ j * (1 - ε) ^ (2 * k + 1 - j) ≤
      ((2 * k + 1).choose j : ℝ) * (ε * (ε * (1 - ε)) ^ k) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set r := j - (k + 1)
    have hj_eq : j = 1 + k + r := by omega
    have hrem : 2 * k + 1 - j = k - r := by omega
    have hrk : r ≤ k := by omega
    have h1ε : ε ≤ 1 - ε := by linarith
    have hpow_le : ε ^ r ≤ (1 - ε) ^ r := pow_le_pow_left₀ hε0 h1ε r
    have hmul : ε ^ j * (1 - ε) ^ (2 * k + 1 - j) ≤ ε * (ε * (1 - ε)) ^ k := by
      rw [hrem, hj_eq, pow_add, pow_add, pow_one, mul_pow]
      calc ε * ε ^ k * ε ^ r * (1 - ε) ^ (k - r)
          ≤ ε * ε ^ k * (1 - ε) ^ r * (1 - ε) ^ (k - r) := by
            have hnn1 : 0 ≤ ε * ε ^ k := by positivity
            have hnn2 : 0 ≤ (1 - ε) ^ (k - r) := by
              have : 0 ≤ 1 - ε := by linarith
              positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hnn1) hnn2
        _ = ε * ε ^ k * ((1 - ε) ^ r * (1 - ε) ^ (k - r)) := by ring
        _ = ε * (ε ^ k * (1 - ε) ^ k) := by
            rw [← pow_add, show r + (k - r) = k by omega]; ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  calc ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * ε ^ j * (1 - ε) ^ (2 * k + 1 - j)
      ≤ ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * (ε * (ε * (1 - ε)) ^ k) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ)) *
          (ε * (ε * (1 - ε)) ^ k) := by rw [Finset.sum_mul]
    _ = (4 : ℝ) ^ k * (ε * (ε * (1 - ε)) ^ k) := by
          have hs : (∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ)) =
              ((∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hs, sum_Icc_choose_odd k]; push_cast; rfl
    _ = ε * (4 * ε * (1 - ε)) ^ k := by
          rw [mul_pow, mul_pow]; ring

end BinomialTail

/-! ### Lemma L3.3 & L3.4: Adaptive repetition block dominance, majority vote, and noisy tree compiler. -/
section NoisyTreeCompiler

variable {Q Ans Out : Type*}

/-- Repeat query `q` sequentially `m` times and pass the `Fin m → Ans` vector to `cont`. -/
def repeatAsk : (m : ℕ) → Q → ((Fin m → Ans) → DetProtocol Q Ans Out) → DetProtocol Q Ans Out
  | 0, _, cont => cont Fin.elim0
  | m + 1, q, cont => .ask q (fun a₀ => repeatAsk m q (fun rest => cont (Fin.cons a₀ rest)))

lemma repeatAsk_usesAtMost (m b : ℕ) (q : Q) (cont : (Fin m → Ans) → DetProtocol Q Ans Out)
    (h : ∀ v, (cont v).UsesAtMost b) :
    (repeatAsk m q cont).UsesAtMost (m + b) := by
  induction m with
  | zero => simpa [repeatAsk] using h Fin.elim0
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega]
    intro a₀
    exact ih (fun rest => cont (Fin.cons a₀ rest)) (fun rest => h (Fin.cons a₀ rest))

lemma evalProbAt_repeatAsk_halt_comp.{u_q, u} {Q : Type u_q} {Ans Out' : Type u} [Fintype Ans]
    (m : ℕ) (q : Q) (N : NoiseKernel Q Ans)
    (g : (Fin m → Ans) → Out') (E : Out' → Prop) (hist : List (Q × Ans)) :
    evalProbAt hist (repeatAsk m q (fun r => .halt (g r))) N E =
    evalProbAt hist (repeatAsk m q .halt) N (fun r => E (g r)) := by
  induction m generalizing Out' hist with
  | zero => rfl
  | succ m ih =>
    unfold repeatAsk evalProbAt
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    dsimp only
    rw [ih (fun rest : Fin m → Ans => g (Fin.cons (α := fun _ => Ans) a rest)) E ((q, a) :: hist)]
    rw [ih (fun rest : Fin m → Ans => Fin.cons (α := fun _ => Ans) a rest) (fun r => E (g r)) ((q, a) :: hist)]

variable [DecidableEq Ans]

/-- Count of corrupted responses in a length-`m` repetition vector. -/
def countErr (aStar : Ans) {m : ℕ} (v : Fin m → Ans) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => v j ≠ aStar)).card

lemma countErr_cons (aStar a₀ : Ans) {m : ℕ} (rest : Fin m → Ans) :
    countErr aStar (Fin.cons a₀ rest) = (if a₀ ≠ aStar then 1 else 0) + countErr aStar rest := by
  unfold countErr
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (0 : Fin (m + 1)) (Finset.univ.image Fin.succ) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
  have h0not : (0 : Fin (m + 1)) ∉ Finset.univ.image Fin.succ := by simp
  rw [Finset.card_filter, huniv, Finset.sum_insert h0not,
      Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h), Finset.card_filter]
  simp

variable [Fintype Ans]

/-- Lemma L3.3: Adaptive supermartingale stochastic dominance over `m` repetitions. -/
lemma adaptive_block_dominance (m : ℕ) (q : Q) (O : Q → Ans) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (N : NoiseKernel Q Ans) (hN : ObeysModel1 O ε N) :
    ∀ (hist : List (Q × Ans)) (s : ℤ),
      evalProbAt hist (repeatAsk m q .halt) N (fun v => s ≤ (countErr (O q) v : ℤ)) ≤
      binomTail ε m s := by
  induction m with
  | zero =>
    intro hist s
    unfold repeatAsk evalProbAt binomTail countErr
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    by_cases hs : s ≤ 0
    · simp [hs]
    · simp [hs, show (0 : ℤ) < s by omega]
  | succ m ih =>
    intro hist s
    unfold repeatAsk evalProbAt
    set p := 1 - (N hist q).prob (O q)
    have hp_le : p ≤ ε := hN hist q
    have hp_eq : (∑ a : Ans, if a ≠ O q then (N hist q).prob a else 0) = p :=
      (N hist q).sum_ne_eq_one_sub (O q)
    have hstep : ∀ a₀ : Ans,
        (N hist q).prob a₀ *
          evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => .halt (Fin.cons a₀ rest))) N
            (fun v => s ≤ (countErr (O q) v : ℤ)) ≤
        (N hist q).prob a₀ * (if a₀ ≠ O q then binomTail ε m (s - 1) else binomTail ε m s) := by
      intro a₀
      apply mul_le_mul_of_nonneg_left _ ((N hist q).nonneg a₀)
      rw [evalProbAt_repeatAsk_halt_comp m q N (fun rest : Fin m → Ans => Fin.cons (α := fun _ => Ans) a₀ rest)]
      by_cases hne : a₀ ≠ O q
      · rw [if_pos hne]
        have hev : (fun r : Fin m → Ans => s ≤ (countErr (O q) (Fin.cons a₀ r) : ℤ)) =
            (fun r : Fin m → Ans => s - 1 ≤ (countErr (O q) r : ℤ)) := by
          ext r; rw [countErr_cons, if_pos hne]; push_cast; omega
        rw [hev]
        exact ih ((q, a₀) :: hist) (s - 1)
      · rw [if_neg hne]
        have hev : (fun r : Fin m → Ans => s ≤ (countErr (O q) (Fin.cons a₀ r) : ℤ)) =
            (fun r : Fin m → Ans => s ≤ (countErr (O q) r : ℤ)) := by
          ext r; rw [countErr_cons, if_neg hne]; simp
        rw [hev]
        exact ih ((q, a₀) :: hist) s
    have hsum_rhs : (∑ a₀ : Ans, (N hist q).prob a₀ *
        (if a₀ ≠ O q then binomTail ε m (s - 1) else binomTail ε m s)) =
        p * binomTail ε m (s - 1) + (1 - p) * binomTail ε m s := by
      have hsplit : ∀ a₀ : Ans,
          (N hist q).prob a₀ * (if a₀ ≠ O q then binomTail ε m (s - 1) else binomTail ε m s) =
          (if a₀ ≠ O q then (N hist q).prob a₀ else 0) * binomTail ε m (s - 1) +
          (if a₀ = O q then (N hist q).prob a₀ else 0) * binomTail ε m s := by
        intro a₀; by_cases h : a₀ = O q <;> simp [h]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1p : (∑ a₀ : Ans, if a₀ = O q then (N hist q).prob a₀ else 0) = 1 - p := by
        simp [p]
      rw [hp_eq, h1p]
    calc ∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => .halt (Fin.cons a₀ rest))) N
              (fun v => s ≤ (countErr (O q) v : ℤ))
        ≤ p * binomTail ε m (s - 1) + (1 - p) * binomTail ε m s := by
          rw [← hsum_rhs]; exact Finset.sum_le_sum (fun a₀ _ => hstep a₀)
      _ = binomTail ε m s + p * (binomTail ε m (s - 1) - binomTail ε m s) := by ring
      _ ≤ binomTail ε m s + ε * (binomTail ε m (s - 1) - binomTail ε m s) := by
          have hdiff : 0 ≤ binomTail ε m (s - 1) - binomTail ε m s :=
            sub_nonneg.mpr (binomTail_mono hε0 hε1 m s)
          nlinarith
      _ = ε * binomTail ε m (s - 1) + (1 - ε) * binomTail ε m s := by ring
      _ = binomTail ε (m + 1) s := (binomTail_pascal ε m s).symm

/-- Strict majority vote over `2k + 1` samples (returns unique majority element if any, else `default`). -/
noncomputable def majVote [Inhabited Ans] {k : ℕ} (v : Fin (2 * k + 1) → Ans) : Ans :=
  if h : ∃ x : Ans, k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = x)).card
  then h.choose
  else default

lemma countErr_ge_of_majVote_ne [Inhabited Ans] {k : ℕ} {aStar : Ans} {v : Fin (2 * k + 1) → Ans}
    (hne : majVote v ≠ aStar) : k + 1 ≤ countErr aStar v := by
  by_contra hlt
  push_neg at hlt
  have hpart : (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)).card +
      (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j ≠ aStar)).card = 2 * k + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
      (p := fun j => v j = aStar)
    simpa [Fintype.card_fin] using h
  have hgood : k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)).card := by
    unfold countErr at hlt; omega
  have hex : ∃ x : Ans, k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = x)).card :=
    ⟨aStar, hgood⟩
  have hmaj : majVote v = hex.choose := dif_pos hex
  have hchoose_ge : k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = hex.choose)).card :=
    hex.choose_spec
  have hne' : hex.choose ≠ aStar := hmaj ▸ hne
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = hex.choose))
      (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne' (h1.2.symm.trans h2.2)
  have hunion_le : (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = hex.choose) ∪
      Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)).card ≤ 2 * k + 1 := by
    calc _ ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * k + 1 := Fintype.card_fin _
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  omega

omit [DecidableEq Ans] in
/-- Union bound chaining a repetition block into a continuation tree (zero transcript boilerplate!). -/
lemma repeatAsk_union_bound (m : ℕ) (q : Q) (N : NoiseKernel Q Ans)
    (cont : (Fin m → Ans) → DetProtocol Q Ans Out) (E : Out → Prop)
    (Ebad : (Fin m → Ans) → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ v hist', ¬ Ebad v → evalProbAt hist' (cont v) N E ≤ c) :
    ∀ hist, evalProbAt hist (repeatAsk m q cont) N E ≤
      evalProbAt hist (repeatAsk m q .halt) N Ebad + c := by
  induction m with
  | zero =>
    intro hist
    dsimp only [repeatAsk]
    by_cases hb : Ebad Fin.elim0
    · have h1 : evalProbAt hist (.halt Fin.elim0) N Ebad = 1 := by simp [evalProbAt, hb]
      rw [h1]
      linarith [evalProbAt_le_one hist (cont Fin.elim0) N E]
    · have h0 : evalProbAt hist (.halt Fin.elim0) N Ebad = 0 := by simp [evalProbAt, hb]
      rw [h0, zero_add]
      exact hgood Fin.elim0 hist hb
  | succ m ih =>
    intro hist
    unfold repeatAsk evalProbAt
    calc ∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => cont (Fin.cons a₀ rest))) N E
        ≤ ∑ a₀ : Ans, (N hist q).prob a₀ *
            (evalProbAt ((q, a₀) :: hist) (repeatAsk m q .halt) N (fun rest => Ebad (Fin.cons a₀ rest)) + c) := by
          apply Finset.sum_le_sum
          intro a₀ _
          apply mul_le_mul_of_nonneg_left _ ((N hist q).nonneg a₀)
          exact ih (fun rest => cont (Fin.cons a₀ rest)) (fun rest => Ebad (Fin.cons a₀ rest))
            (fun rest hist' hnb => hgood (Fin.cons a₀ rest) hist' hnb) ((q, a₀) :: hist)
      _ = (∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q .halt) N (fun rest => Ebad (Fin.cons a₀ rest))) +
          (∑ a₀ : Ans, (N hist q).prob a₀) * c := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = evalProbAt hist (repeatAsk (m + 1) q .halt) N Ebad + c := by
          rw [(N hist q).sum_eq_one, one_mul]
          congr 1
          change _ = ∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => .halt (Fin.cons a₀ rest))) N Ebad
          apply Finset.sum_congr rfl
          intro a₀ _
          congr 1
          exact (evalProbAt_repeatAsk_halt_comp m q N
            (fun rest : Fin m → Ans => Fin.cons (α := fun _ => Ans) a₀ rest) Ebad ((q, a₀) :: hist)).symm

/-- Majority-vote noisy decision-tree compiler: repeats every logical query `2k + 1` times. -/
noncomputable def compileTree [Inhabited Ans] (k : ℕ) : DetProtocol Q Ans Out → DetProtocol Q Ans Out
  | .halt out => .halt out
  | .ask q cont => repeatAsk (2 * k + 1) q (fun v => compileTree k (cont (majVote v)))

lemma compileTree_usesAtMost [Inhabited Ans] (k : ℕ) :
    ∀ {d : ℕ} {T : DetProtocol Q Ans Out}, T.UsesAtMost d →
      (compileTree k T).UsesAtMost (d * (2 * k + 1)) := by
  intro d
  induction d with
  | zero =>
    intro T hT
    cases T with
    | halt out => simp [compileTree, DetProtocol.UsesAtMost]
    | ask _ _ => exact False.elim hT
  | succ d ih =>
    intro T hT
    cases T with
    | halt out => simp [compileTree, DetProtocol.UsesAtMost]
    | ask q cont =>
      unfold compileTree
      have heq : (d + 1) * (2 * k + 1) = (2 * k + 1) + d * (2 * k + 1) := by ring
      rw [heq]
      exact repeatAsk_usesAtMost (2 * k + 1) (d * (2 * k + 1)) q _ (fun v => ih (hT (majVote v)))

/-- Lemma L3.4: Noisy decision-tree compiler error bound under arbitrary adaptive Model (i) noise. -/
lemma noisy_tree_compiler [Inhabited Ans] (k : ℕ) (O : Q → Ans) {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (N : NoiseKernel Q Ans) (hN : ObeysModel1 O ε N) :
    ∀ {d : ℕ} (T : DetProtocol Q Ans Out), T.UsesAtMost d → ∀ hist,
      evalProbAt hist (compileTree k T) N (fun out => out ≠ T.evalDet O) ≤
        (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by
  intro d
  induction d with
  | zero =>
    intro T hT hist
    cases T with
    | halt out => simp [compileTree, DetProtocol.evalDet, evalProbAt]
    | ask _ _ => exact False.elim hT
  | succ d ih =>
    intro T hT hist
    cases T with
    | halt out =>
      simp only [compileTree, DetProtocol.evalDet, evalProbAt, ne_eq, not_true_eq_false, ite_false]
      have h1ε : 0 ≤ 1 - ε := by linarith
      positivity
    | ask q cont =>
      unfold compileTree DetProtocol.evalDet
      have hc_nn : 0 ≤ (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by
        have h1ε : 0 ≤ 1 - ε := by linarith
        positivity
      have hub := repeatAsk_union_bound (2 * k + 1) q N
        (fun v => compileTree k (cont (majVote v)))
        (fun out => out ≠ (cont (O q)).evalDet O)
        (fun v => majVote v ≠ O q)
        hc_nn
        (fun v hist' hgood => by
          push_neg at hgood
          dsimp only
          rw [hgood]
          exact ih (cont (O q)) (hT (O q)) hist')
        hist
      have hblk : evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N (fun v => majVote v ≠ O q) ≤
          ε * (4 * ε * (1 - ε)) ^ k := by
        calc evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N (fun v => majVote v ≠ O q)
            ≤ evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N
                (fun v => ((k : ℤ) + 1) ≤ (countErr (O q) v : ℤ)) := by
              apply evalProbAt_mono
              intro v hne
              have := countErr_ge_of_majVote_ne hne
              omega
          _ ≤ binomTail ε (2 * k + 1) (k + 1) :=
              adaptive_block_dominance (2 * k + 1) q O hε0 (by linarith) N hN hist (k + 1)
          _ ≤ ε * (4 * ε * (1 - ε)) ^ k := binomTail_maj_bound k hε0 hεhalf
      calc evalProbAt hist (repeatAsk (2 * k + 1) q (fun v => compileTree k (cont (majVote v)))) N
              (fun out => out ≠ (cont (O q)).evalDet O)
          ≤ evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N (fun v => majVote v ≠ O q) +
              (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := hub
        _ ≤ ε * (4 * ε * (1 - ε)) ^ k + (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by linarith
        _ = ((d + 1 : ℕ) : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by push_cast; ring

end NoisyTreeCompiler

/-- Lemma L3.5: Exact collapse of Model (ii) for `0 ≤ δ < 1`. -/
lemma withinDist_iff_eq_of_lt_one {n : ℕ} (mode : OracleMode) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (a b : Answer n mode) : WithinDist mode a b δ ↔ a = b := by
  cases mode with
  | singleSet =>
    cases a with
    | none =>
      cases b with
      | none => simp [WithinDist, hδ0]
      | some C₂ => simp [WithinDist]
    | some C₁ =>
      cases b with
      | none => simp [WithinDist]
      | some C₂ =>
        dsimp [WithinDist]
        constructor
        · intro h
          have h0 : (symmDiff C₁ C₂).card = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ ((symmDiff C₁ C₂).card : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
            linarith
          have hemp : symmDiff C₁ C₂ = ∅ := Finset.card_eq_zero.mp h0
          rw [Option.some.injEq]
          exact symmDiff_eq_bot.mp hemp
        · intro h
          rw [Option.some.injEq] at h; subst h
          simp [symmDiff_self, hδ0]
  | familySet =>
    dsimp [WithinDist]
    constructor
    · intro h
      have h0 : (symmDiff a b).card = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ ((symmDiff a b).card : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      exact symmDiff_eq_bot.mp (Finset.card_eq_zero.mp h0)
    · rintro rfl
      simp [symmDiff_self, hδ0]

lemma obeysModel2Prob_iff_model1_of_lt_one {n : ℕ} (mode : OracleMode) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (O : Query n → Answer n mode) (ε : ℝ)
    (N : NoiseKernel (Query n) (Answer n mode)) :
    ObeysModel2Prob mode O δ ε N ↔ ObeysModel1 O ε N := by
  unfold ObeysModel2Prob ObeysModel1
  apply forall_congr'; intro hist
  apply forall_congr'; intro q
  have hsum : (∑ a : Answer n mode, if ¬ WithinDist mode a (O q) δ then (N hist q).prob a else 0) =
      1 - (N hist q).prob (O q) := by
    rw [← (N hist q).sum_ne_eq_one_sub (O q)]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a = O q
    · simp [h, withinDist_iff_eq_of_lt_one mode hδ0 hδ1]
    · simp [h, withinDist_iff_eq_of_lt_one mode hδ0 hδ1]
  rw [hsum]

lemma obeysModel2Det_iff_model1_zero_of_lt_one {n : ℕ} (mode : OracleMode) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (O : Query n → Answer n mode)
    (N : NoiseKernel (Query n) (Answer n mode)) :
    ObeysModel2Det mode O δ N ↔ ObeysModel1 O 0 N :=
  obeysModel2Prob_iff_model1_of_lt_one mode hδ0 hδ1 O 0 N

/-- Explicit constructive upper-bound budget `B_up(n, ε, η)`. -/
noncomputable def upperRepK (n : ℕ) (ε η : ℝ) : ℕ :=
  if ε = 0 then 0
  else Nat.ceil (rlog ((n.choose 2 : ℝ) * ε / η) / rlog (1 / (4 * ε * (1 - ε))))

noncomputable def upperBudget (n : ℕ) (ε η : ℝ) : ℕ :=
  n.choose 2 * (2 * upperRepK n ε η + 1)

/-- Theorem B2: Constructive Model (i) upper bound for all `n ≥ 2`, `ε ∈ [0, 1/2)`. -/
theorem model1_upper_bound (mode : OracleMode) {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hη0 : 0 ≤ η)
    (hcase : ε = 0 ∨ 0 < η) {B : ℕ} (hB : upperBudget n ε η ≤ B) :
    AchievableModel1 mode n X Y ε η B := by
  set k := upperRepK n ε η
  set P := compileTree k (closureTree mode X Y)
  have hP_use : P.UsesAtMost B :=
    DetProtocol.usesAtMost_mono hB (compileTree_usesAtMost k (closureTree_usesAtMost mode X Y))
  refine ⟨RandProtocol.ofDet P hP_use, ?_⟩
  intro m G hnoYX O hO N hN
  rw [evalRand_ofDet]
  have hdet_ok : Correct G X Y ((closureTree mode X Y).evalDet O) :=
    closureTree_correct mode G hXY hnoYX hO
  have herr_le : evalProb P N (fun out => ¬ Correct G X Y out) ≤
      (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by
    calc evalProb P N (fun out => ¬ Correct G X Y out)
        ≤ evalProb P N (fun out => out ≠ (closureTree mode X Y).evalDet O) := by
          apply evalProb_mono
          intro out hnc heq
          exact hnc (heq ▸ hdet_ok)
      _ ≤ (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) :=
          noisy_tree_compiler k O hε0 (le_of_lt hεhalf) N hN (closureTree mode X Y)
            (closureTree_usesAtMost mode X Y) []
  have htail_le_η : (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) ≤ η := by
    by_cases hεz : ε = 0
    · subst hεz; simp [hη0]
    · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
      have hηpos : 0 < η := hcase.resolve_left hεz
      have hDpos_nat : 0 < n.choose 2 := Nat.choose_pos hn
      have hDpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr hDpos_nat
      have hq_pos : 0 < 4 * ε * (1 - ε) := by
        have : 0 < 1 - ε := by linarith
        positivity
      have hq_lt1 : 4 * ε * (1 - ε) < 1 := by
        have hsq : 0 < (1 - 2 * ε) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      have hinv_gt1 : 1 < 1 / (4 * ε * (1 - ε)) := by
        rw [one_lt_div hq_pos]; exact hq_lt1
      have hlog_pos : 0 < rlog (1 / (4 * ε * (1 - ε))) := rlog_pos hinv_gt1
      have hk_ge : rlog ((n.choose 2 : ℝ) * ε / η) / rlog (1 / (4 * ε * (1 - ε))) ≤ (k : ℝ) := by
        dsimp [k, upperRepK]
        rw [if_neg hεz]
        exact Nat.le_ceil _
      have hk_mul : rlog ((n.choose 2 : ℝ) * ε / η) ≤ (k : ℝ) * rlog (1 / (4 * ε * (1 - ε))) :=
        (div_le_iff₀ hlog_pos).mp hk_ge
      have hlog_lhs : rlog ((n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η) ≤ 0 := by
        have hnum_pos : 0 < (n.choose 2 : ℝ) * ε := mul_pos hDpos hεpos
        have hpow_pos : 0 < (4 * ε * (1 - ε)) ^ k := pow_pos hq_pos k
        have hrew : (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η =
            ((n.choose 2 : ℝ) * ε / η) * (4 * ε * (1 - ε)) ^ k := by ring
        rw [hrew, rlog_mul (div_pos hnum_pos hηpos) hpow_pos, rlog_pow hq_pos k]
        have hlog_inv : rlog (1 / (4 * ε * (1 - ε))) = -rlog (4 * ε * (1 - ε)) := by
          rw [one_div, rlog_inv hq_pos]
        rw [hlog_inv] at hk_mul
        linarith
      have hratio_pos : 0 < (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η := by positivity
      have hratio_le1 : (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η ≤ 1 := by
        calc (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η
            = rexp (rlog ((n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η)) := (rexp_rlog hratio_pos).symm
          _ ≤ rexp 0 := rexp_le_rexp.mpr hlog_lhs
          _ = 1 := rexp_zero
      exact (div_le_one hηpos).mp hratio_le1
  linarith [evalProb_add_compl P N (Correct G X Y)]

/-- Proposition B0: Trivial 0-query uniform guessing achieves `η = 1 - 1 / (2^(n-2) + 1)`. -/
theorem trivial_zero_query_guessing (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {η : ℝ}
    (hη : 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η) (B : ℕ) :
    ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
      ∀ (m : ℕ) (G : CausalDAG n m) (N : NoiseKernel (Query n) (Answer n mode)),
        1 - η ≤ evalRand π N (Correct G X Y) := by
  set W : Finset (Fin n) := (Finset.univ.erase X).erase Y
  have hW_card : W.card = n - 2 := by
    have hY_in : Y ∈ (Finset.univ : Finset (Fin n)).erase X :=
      Finset.mem_erase.mpr ⟨hXY.symm, Finset.mem_univ Y⟩
    rw [Finset.card_erase_of_mem hY_in, Finset.card_erase_of_mem (Finset.mem_univ X),
        Finset.card_univ, Fintype.card_fin]
    omega
  set Cand : Finset (Output n) := insert none (W.powerset.image some)
  have hCand_card : Cand.card = 2 ^ (n - 2) + 1 := by
    have hnone_not : (none : Output n) ∉ W.powerset.image some := by simp
    rw [Finset.card_insert_of_notMem hnone_not,
        Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_powerset, hW_card]
  have hpos : 0 < Cand.card := by rw [hCand_card]; exact Nat.succ_pos _
  let e : Fin Cand.card ≃ { o : Output n // o ∈ Cand } := (Fintype.equivFinOfCardEq (Fintype.card_coe Cand)).symm
  let π : RandProtocol (Query n) (Answer n mode) (Output n) B :=
    { numCoins := Cand.card
      hCoins := hpos
      weights := @PMF_fin.uniform (Fin Cand.card) _ ⟨⟨0, hpos⟩⟩
      tree := fun i => .halt (e i).1
      hBudget := fun _ => by cases B <;> trivial }
  refine ⟨π, ?_⟩
  intro m G N
  have hex_win : ∃ o ∈ Cand, Correct G X Y o := by
    by_cases hA : ∃ S : Finset (Fin n), IsValidAdjSet G X Y S
    · rcases hA with ⟨S, hS⟩
      have hSW : S ⊆ W := by
        intro v hv
        simp only [W, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hS.2.1 (h ▸ hv), fun h => hS.1 (h ▸ hv)⟩
      refine ⟨some S, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hSW, rfl⟩), ?_⟩
      exact Or.inl ⟨⟨S, hS⟩, ⟨S, hS, rfl⟩⟩
    · exact ⟨none, Finset.mem_insert_self none _, Or.inr ⟨hA, rfl⟩⟩
  rcases hex_win with ⟨o₀, ho₀, hok⟩
  set i₀ : Fin Cand.card := e.symm ⟨o₀, ho₀⟩
  have hterm : ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ evalRand π N (Correct G X Y) := by
    unfold evalRand
    have hsingle : π.weights.prob i₀ * evalProb (π.tree i₀) N (Correct G X Y) ≤
        ∑ i : Fin π.numCoins, π.weights.prob i * evalProb (π.tree i) N (Correct G X Y) :=
      Finset.single_le_sum (fun i _ => mul_nonneg (π.weights.nonneg i) (evalProb_nonneg _ _ _))
        (Finset.mem_univ i₀)
    have hval : π.weights.prob i₀ * evalProb (π.tree i₀) N (Correct G X Y) =
        ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ := by
      have heval : evalProb (π.tree i₀) N (Correct G X Y) = 1 := by
        change evalProb (.halt (e (e.symm ⟨o₀, ho₀⟩)).1) N (Correct G X Y) = 1
        rw [Equiv.apply_symm_apply]
        simp [evalProb, evalProbAt, hok]
      rw [heval, mul_one]
      change (Fintype.card (Fin Cand.card) : ℝ)⁻¹ = _
      rw [Fintype.card_fin, hCand_card]
    linarith
  linarith

end NoisyProtocols

/-!
## Section 4: Model (ii) Set-Erasure (`δ ≥ 1`) & Model (i) Threshold (`ε ≥ 1/2`)
-/

section ImpossibilityFamilies

/-- Observed vertices other than `X` and `Y`. -/
def otherVerts {n : ℕ} (X Y : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase X).erase Y

lemma mem_otherVerts {n : ℕ} {X Y v : Fin n} :
    v ∈ otherVerts X Y ↔ v ≠ X ∧ v ≠ Y := by
  simp [otherVerts, and_comm]

lemma card_otherVerts {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y) :
    (otherVerts X Y).card = n - 2 := by
  have hY_in : Y ∈ (Finset.univ : Finset (Fin n)).erase X :=
    Finset.mem_erase.mpr ⟨hXY.symm, Finset.mem_univ Y⟩
  rw [otherVerts, Finset.card_erase_of_mem hY_in, Finset.card_erase_of_mem (Finset.mem_univ X),
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Canonical equivalence indexing `V \ {X, Y}` by `Fin (n - 2)`. -/
noncomputable def otherEquiv {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y) :
    Fin (n - 2) ≃ { v : Fin n // v ∈ otherVerts X Y } :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_otherVerts hXY])).symm

/-! ### Lemma L4.1: Chain Family `chainDAG` and `unadjChainDAG` (All `n ≥ 2`) -/

section ChainFamily

variable {n : ℕ} (X Y : Fin n)

def chainRem (S : Finset (Fin n)) : Finset (Fin n) :=
  otherVerts X Y \ S

def isMinRem (S : Finset (Fin n)) (w : Fin n) : Prop :=
  w ∈ chainRem X Y S ∧ ∀ u ∈ chainRem X Y S, w ≤ u

def isNextRem (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ chainRem X Y S ∧ v ∈ chainRem X Y S ∧ u < v ∧ ∀ w ∈ chainRem X Y S, u < w → v ≤ w

/-- Pure-observed chain DAG `G^(S)` (`m = 0`) for `S ⊆ V \ {X, Y}`:
edges `X → Y`, `z → X, z → Y` (`z ∈ S`), and directed chain `Y → w₁ → ... → w_r` on `(V \ {X, Y}) \ S`. -/
noncomputable def chainDAG (hXY : X ≠ Y) (S : Finset (Fin n)) (hS : S ⊆ otherVerts X Y) :
    CausalDAG n 0 where
  edge a b :=
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (u ∈ S ∧ (v = X ∨ v = Y)) ∨
        (u = Y ∧ isMinRem X Y S v) ∨
        isNextRem X Y S u v
    | _, _ => False
  topo a :=
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v =>
        if v ∈ S then 1
        else if v = X then 2
        else if v = Y then 3
        else 4 + v.val
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr j => exact Fin.elim0 j
      | inl v =>
        have hXS : X ∉ S := fun h => (mem_otherVerts.mp (hS h)).1 rfl
        have hYS : Y ∉ S := fun h => (mem_otherVerts.mp (hS h)).2 rfl
        rcases hab with ⟨rfl, rfl⟩ | ⟨huS, rfl | rfl⟩ | ⟨rfl, hvmin⟩ | hnext
        · simp [hXS, hYS, hXY.symm]
        · simp [huS, hXS]
        · simp [huS, hYS, hXY.symm]
        · have hvS : v ∉ S := (Finset.mem_sdiff.mp hvmin.1).2
          have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hvmin.1).1
          simp only [hYS, hvS, hvO.1, hvO.2, hXY.symm, ite_false, ite_true]
          omega
        · have huS : u ∉ S := (Finset.mem_sdiff.mp hnext.1).2
          have huO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1
          have hvS : v ∉ S := (Finset.mem_sdiff.mp hnext.2.1).2
          have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.2.1).1
          simp only [huS, huO.1, huO.2, hvS, hvO.1, hvO.2, ite_false]
          have hlt : u.val < v.val := hnext.2.2.1
          omega

/-- Unadjustable chain DAG `G_unadj` (`m = 1`): `U₀ → X, U₀ → Y, X → Y`, chain `Y → w₁ → ... → w_{n-2}`. -/
noncomputable def unadjChainDAG (hXY : X ≠ Y) : CausalDAG n 1 where
  edge a b :=
    match a, b with
    | Sum.inr _, Sum.inl v => v = X ∨ v = Y
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (u = Y ∧ isMinRem X Y ∅ v) ∨
        isNextRem X Y ∅ u v
    | _, _ => False
  topo a :=
    match a with
    | Sum.inr _ => 0
    | Sum.inl v =>
        if v = X then 2
        else if v = Y then 3
        else 4 + v.val
  acyclic := by
    intro a b hab
    cases a with
    | inr i =>
      cases b with
      | inr j => exact False.elim hab
      | inl v =>
        rcases hab with rfl | rfl
        · simp
        · simp [hXY.symm]
    | inl u =>
      cases b with
      | inr j => exact False.elim hab
      | inl v =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, hvmin⟩ | hnext
        · simp [hXY.symm]
        · have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hvmin.1).1
          simp only [hvO.1, hvO.2, hXY.symm, ite_false, ite_true]
          omega
        · have huO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1
          have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.2.1).1
          simp only [huO.1, huO.2, hvO.1, hvO.2, ite_false]
          have hlt : u.val < v.val := hnext.2.2.1
          omega

lemma chainDAG_no_Y_to_X (hXY : X ≠ Y) (S : Finset (Fin n)) (hS : S ⊆ otherVerts X Y) :
    ¬ Reaches (chainDAG X Y hXY S hS).edge (Sum.inl Y) (Sum.inl X) := by
  intro h
  have hle := reaches_topo_le (chainDAG X Y hXY S hS).acyclic h
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  simp [chainDAG, hXS, hYS, hXY.symm] at hle

lemma unadjChainDAG_no_Y_to_X (hXY : X ≠ Y) :
    ¬ Reaches (unadjChainDAG X Y hXY).edge (Sum.inl Y) (Sum.inl X) := by
  intro h
  have hle := reaches_topo_le (unadjChainDAG X Y hXY).acyclic h
  simp [unadjChainDAG, hXY.symm] at hle

/-- Every vertex in `rem S` is reachable from `Y` in `chainDAG S` via a forward path avoiding `{X}`
and avoiding every vertex `> w` (in fact visiting only `{Y} ∪ {u ∈ rem S | u ≤ w}`). -/
private lemma chain_reaches_rem_avoid {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    {Avoid : Set (Fin n ⊕ Fin 0)} {w : Fin n} (hw : w ∈ chainRem X Y S)
    (hY : Sum.inl Y ∉ Avoid) (hprev : ∀ u ∈ chainRem X Y S, u < w → Sum.inl u ∉ Avoid) :
    DirPathAvoid (chainDAG X Y hXY S hS).edge Avoid (Sum.inl Y) (Sum.inl w) := by
  suffices ∀ k (v : Fin n), v.val ≤ k → v ∈ chainRem X Y S →
      (∀ u ∈ chainRem X Y S, u < v → Sum.inl u ∉ Avoid) →
      DirPathAvoid (chainDAG X Y hXY S hS).edge Avoid (Sum.inl Y) (Sum.inl v) from
    this w.val w le_rfl hw hprev
  intro k
  induction k with
  | zero =>
    intro v hv_le hv _
    have hvmin : isMinRem X Y S v := ⟨hv, fun u _ => by change v.val ≤ u.val; omega⟩
    have hedge : (chainDAG X Y hXY S hS).edge (Sum.inl Y) (Sum.inl v) := Or.inr (Or.inr (Or.inl ⟨rfl, hvmin⟩))
    exact ⟨.cons (Or.inl hedge) .nil, Nat.succ_pos 0, ⟨hedge, trivial⟩, hY, trivial⟩
  | succ k ih =>
    intro v hv_le hv hprev_v
    set below := (chainRem X Y S).filter (fun u => u < v)
    by_cases hne : below.Nonempty
    · set u := below.max' hne
      have hu_mem : u ∈ below := Finset.max'_mem below hne
      have hu_rem : u ∈ chainRem X Y S := (Finset.mem_filter.mp hu_mem).1
      have hu_lt : u < v := (Finset.mem_filter.mp hu_mem).2
      have hnext : isNextRem X Y S u v := by
        refine ⟨hu_rem, hv, hu_lt, fun w' hw' huw => ?_⟩
        by_contra hgt
        push_neg at hgt
        have hw_below : w' ∈ below := Finset.mem_filter.mpr ⟨hw', hgt⟩
        have hle := Finset.le_max' below w' hw_below
        exact not_lt.mpr hle huw
      have hu_le_k : u.val ≤ k := by have : u.val < v.val := hu_lt; omega
      rcases ih u hu_le_k hu_rem (fun x hx hxu => hprev_v x hx (lt_trans hxu hu_lt)) with
        ⟨wp, hlp, hfp, hYp, hip⟩
      have hedge : (chainDAG X Y hXY S hS).edge (Sum.inl u) (Sum.inl v) :=
        Or.inr (Or.inr (Or.inr hnext))
      refine ⟨wp.append (.cons (Or.inl hedge) .nil), by simp, DAGWalk.allFwd_append hfp ⟨hedge, trivial⟩, hYp, ?_⟩
      rw [DAGWalk.internalSatisfies_append_iff hlp (q := .cons (Or.inl hedge) .nil) (Nat.succ_pos 0)]
      exact ⟨hip, trivial, hprev_v u hu_rem hu_lt⟩
    · have hvmin : isMinRem X Y S v := by
        refine ⟨hv, fun u hu => ?_⟩
        by_contra hlt
        push_neg at hlt
        exact hne ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have hedge : (chainDAG X Y hXY S hS).edge (Sum.inl Y) (Sum.inl v) := Or.inr (Or.inr (Or.inl ⟨rfl, hvmin⟩))
      exact ⟨.cons (Or.inl hedge) .nil, Nat.succ_pos 0, ⟨hedge, trivial⟩, hY, trivial⟩

/-- No-jump lemma on `chainDAG`: a forward path from `Y` or `{x ∈ rem S | x < u}` to `w > u` (`u, w ∈ rem S`)
MUST pass through `u`, hence cannot avoid `u` internally. -/
private lemma chain_no_jump {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    {Avoid : Set (Fin n ⊕ Fin 0)} {a w : Fin n} (u : Fin n) (hu : u ∈ chainRem X Y S)
    (hu_av : Sum.inl u ∈ Avoid) (ha : a = Y ∨ (a ∈ chainRem X Y S ∧ a < u))
    (hw : w ∈ chainRem X Y S) (huw : u < w) :
    ¬ DirPathAvoid (chainDAG X Y hXY S hS).edge Avoid (Sum.inl a) (Sum.inl w) := by
  rintro ⟨p, hlp, hfp, hav, hip⟩
  suffices ∀ {x y : Fin n ⊕ Fin 0} (p' : DAGWalk (chainDAG X Y hXY S hS).edge x y),
      0 < p'.length → p'.AllFwd → x ∉ Avoid →
      DAGWalk.InternalSatisfies (fun z => z ∉ Avoid) p' →
      (∃ a', x = Sum.inl a' ∧ (a' = Y ∨ (a' ∈ chainRem X Y S ∧ a' < u))) →
      y = Sum.inl w → False from
    this p hlp hfp hav hip ⟨a, rfl, ha⟩ rfl
  intro x y p'
  induction p' with
  | nil => intro hl; exact absurd hl (Nat.lt_irrefl 0)
  | @cons x₁ mid y₁ _ rest ih =>
    intro _ hfd hx_av hint ⟨a', hx', ha'⟩ hy'
    subst hx'; subst hy'
    cases mid with
    | inr i => exact Fin.elim0 i
    | inl m₁ =>
      have hm_le_u : m₁ ∈ chainRem X Y S ∧ m₁ ≤ u := by
        have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
        have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
        rcases ha' with rfl | ⟨ha_rem, ha_lt⟩
        · rcases hfd.1 with ⟨hYX, _⟩ | ⟨hYS', _⟩ | ⟨_, hmin⟩ | hnext
          · exact absurd hYX.symm hXY
          · exact absurd hYS' hYS
          · exact ⟨hmin.1, hmin.2 u hu⟩
          · exact absurd (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1).2 (by simp)
        · have haO := mem_otherVerts.mp (Finset.mem_sdiff.mp ha_rem).1
          have haS := (Finset.mem_sdiff.mp ha_rem).2
          rcases hfd.1 with ⟨haX, _⟩ | ⟨haS', _⟩ | ⟨haY, _⟩ | hnext
          · exact absurd haX haO.1
          · exact absurd haS' haS
          · exact absurd haY haO.2
          · exact ⟨hnext.2.1, hnext.2.2.2 u hu ha_lt⟩
      cases rest with
      | nil =>
        exact not_lt.mpr hm_le_u.2 huw
      | cons _ _ =>
        by_cases hmu : m₁ = u
        · subst hmu; exact hint.1 hu_av
        · have hmlt : m₁ < u := lt_of_le_of_ne hm_le_u.2 hmu
          exact ih (Nat.succ_pos _) hfd.2 hint.1 hint.2 ⟨m₁, rfl, Or.inr ⟨hm_le_u.1, hmlt⟩⟩ rfl

/-- Descendants of `{X, Y}` in `chainDAG S` are exactly `{X, Y} ∪ rem S` (disjoint from `S`). -/
lemma chainDAG_descXY {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y} (v : Fin n) :
    v ∈ descXY (chainDAG X Y hXY S hS) X Y ↔ v = X ∨ v = Y ∨ v ∈ chainRem X Y S := by
  rw [mem_descXY]
  constructor
  · rintro (hXv | hYv)
    · by_cases hvS : v ∈ S
      · have hle := reaches_topo_le (chainDAG X Y hXY S hS).acyclic hXv
        have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
        simp [chainDAG, hXS, hvS] at hle
      · by_cases hvX : v = X
        · exact Or.inl hvX
        · by_cases hvY : v = Y
          · exact Or.inr (Or.inl hvY)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨hvX, hvY⟩, hvS⟩))
    · by_cases hvS : v ∈ S
      · have hle := reaches_topo_le (chainDAG X Y hXY S hS).acyclic hYv
        have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
        simp [chainDAG, hYS, hvS, hXY.symm] at hle
      · by_cases hvX : v = X
        · exact Or.inl hvX
        · by_cases hvY : v = Y
          · exact Or.inr (Or.inl hvY)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨hvX, hvY⟩, hvS⟩))
  · rintro (rfl | rfl | hvrem)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr Relation.ReflTransGen.refl
    · rcases chain_reaches_rem_avoid X Y (hXY := hXY) (hS := hS) (Avoid := ∅) hvrem (by simp) (by simp) with
        ⟨wp, _, hfp, _, _⟩
      exact Or.inr (DAGWalk.allFwd_reaches hfp)

/-- Predicate capturing when `(A, B; T)` is open to a confounding arc from `{X, Y}`-common-cause in `chainDAG S`. -/
def ChainPairOpen (S : Finset (Fin n)) (A B : Fin n) (T : Finset (Fin n)) : Prop :=
  (A = X ∧ (B = Y ∨ (B ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < B → u ∉ T))) ∨
  (B = X ∧ (A = Y ∨ (A ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < A → u ∉ T)))

/-- Exact characterization of confounding arcs in `chainDAG S` (L4.1 core). -/
lemma chainDAG_hasConfoundingArc_iff {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    {A B : Fin n} (hAB : A ≠ B) (T : Finset (Fin n)) :
    HasConfoundingArc (chainDAG X Y hXY S hS) A B T ↔
      ChainPairOpen X Y S A B T ∧ ∃ z ∈ S, z ∉ T := by
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  -- Helper: from `inl X`, any forward path avoiding `Obs` has length 0 (target = `X`) OR
  -- first edge is `X → Y` (so `Y ∉ Obs` and continues from `Y`).
  have hfromX : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin 0)},
      DirPathAvoid (chainDAG X Y hXY S hS).edge Obs (Sum.inl X) (Sum.inl t) →
      t = Y ∨ (Sum.inl Y ∉ Obs ∧ DirPathAvoid (chainDAG X Y hXY S hS).edge Obs (Sum.inl Y) (Sum.inl t)) := by
    intro t Obs ⟨w, hlw, hfw, _, hiw⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr i => exact Fin.elim0 i
      | inl m₁ =>
        have hmY : m₁ = Y := by
          rcases hfw.1 with ⟨_, rfl⟩ | ⟨hXS', _⟩ | ⟨hXY', _⟩ | hnext
          · rfl
          · exact absurd hXS' hXS
          · exact absurd hXY' hXY
          · exact absurd (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1).1 (by simp)
        subst hmY
        cases rest with
        | nil => exact Or.inl rfl
        | cons h' r' => exact Or.inr ⟨hiw.1, .cons h' r', Nat.succ_pos _, hfw.2, hiw.1, hiw.2⟩
  -- Helper: from `inl Y`, any forward path reaches some `t ∈ chainRem X Y S` with `∀ u < t, inl u ∉ Obs`.
  have hfromY : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin 0)},
      DirPathAvoid (chainDAG X Y hXY S hS).edge Obs (Sum.inl Y) (Sum.inl t) →
      t ∈ chainRem X Y S ∧ (∀ u ∈ chainRem X Y S, u < t → Sum.inl u ∉ Obs) := by
    intro t Obs hdp
    rcases hdp with ⟨w, hlw, hfw, hYav, hiw⟩
    have ht_rem : t ∈ chainRem X Y S := by
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr i => exact Fin.elim0 i
        | inl m₁ =>
          have hm_rem : m₁ ∈ chainRem X Y S := by
            rcases hfw.1 with ⟨hYX, _⟩ | ⟨hYS', _⟩ | ⟨_, hmin⟩ | hnext
            · exact absurd hYX.symm hXY
            · exact absurd hYS' hYS
            · exact hmin.1
            · exact absurd (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1).2 (by simp)
          have htopo_lt : 3 < (chainDAG X Y hXY S hS).topo (Sum.inl t) := by
            have h1 := (chainDAG X Y hXY S hS).acyclic _ _ hfw.1
            have h2 := reaches_topo_le (chainDAG X Y hXY S hS).acyclic (DAGWalk.allFwd_reaches hfw.2)
            have hYt : (chainDAG X Y hXY S hS).topo (Sum.inl Y) = 3 := by simp [chainDAG, hYS, hXY.symm]
            omega
          by_cases htS : t ∈ S
          · simp [chainDAG, htS] at htopo_lt
          · by_cases htX : t = X
            · subst htX; simp [chainDAG, hXS] at htopo_lt
            · by_cases htY : t = Y
              · subst htY; simp [chainDAG, hYS, hXY.symm] at htopo_lt
              · exact Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨htX, htY⟩, htS⟩
    refine ⟨ht_rem, fun u hu hut huObs => ?_⟩
    exact chain_no_jump X Y u hu huObs (Or.inl rfl) ht_rem hut ⟨w, hlw, hfw, hYav, hiw⟩
  constructor
  · intro harc
    rcases confoundingArc_exists_branch_peak (chainDAG X Y hXY S hS) hAB harc with
      ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
    cases c with
    | inr i => exact Fin.elim0 i
    | inl z =>
      cases a₁ with
      | inr i => exact Fin.elim0 i
      | inl va =>
        cases b₁ with
        | inr i => exact Fin.elim0 i
        | inl vb =>
          have hne_v : va ≠ vb := fun h => hab₁ (congrArg Sum.inl h)
          have hzS : z ∈ S := by
            by_contra hznot
            rcases hca with ⟨rfl, rfl⟩ | ⟨hz', _⟩ | ⟨rfl, hmin_a⟩ | hnext_a
            · rcases hcb with ⟨_, rfl⟩ | ⟨hz', _⟩ | ⟨hXY', _⟩ | hnext_b
              · exact hne_v rfl
              · exact hznot hz'
              · exact hXY hXY'
              · exact (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext_b.1).1).1 rfl
            · exact hznot hz'
            · rcases hcb with ⟨hYX, _⟩ | ⟨hz', _⟩ | ⟨_, hmin_b⟩ | hnext_b
              · exact hXY hYX.symm
              · exact hznot hz'
              · exact hne_v (le_antisymm (hmin_a.2 vb hmin_b.1) (hmin_b.2 va hmin_a.1))
              · exact (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext_b.1).1).2 rfl
            · have hzO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext_a.1).1
              rcases hcb with ⟨hzX, _⟩ | ⟨hz', _⟩ | ⟨hzY, _⟩ | hnext_b
              · exact hzO.1 hzX
              · exact hznot hz'
              · exact hzO.2 hzY
              · exact hne_v (le_antisymm (hnext_a.2.2.2 vb hnext_b.2.1 hnext_b.2.2.1)
                  (hnext_b.2.2.2 va hnext_a.2.1 hnext_a.2.2.1))
          have hzT : z ∉ T := fun h => hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
          have hva_XY : va = X ∨ va = Y := by
            rcases hca with ⟨hX, _⟩ | ⟨_, h⟩ | ⟨hY, _⟩ | hnext
            · exact absurd (hX ▸ hzS) hXS
            · exact h
            · exact absurd (hY ▸ hzS) hYS
            · exact absurd hzS (Finset.mem_sdiff.mp hnext.1).2
          have hvb_XY : vb = X ∨ vb = Y := by
            rcases hcb with ⟨hX, _⟩ | ⟨_, h⟩ | ⟨hY, _⟩ | hnext
            · exact absurd (hX ▸ hzS) hXS
            · exact h
            · exact absurd (hY ▸ hzS) hYS
            · exact absurd hzS (Finset.mem_sdiff.mp hnext.1).2
          -- Case analysis on `(va, vb) = (X, Y)` vs `(Y, X)`
          have hcheck : ∀ {P Q : Fin n}, P ≠ Q →
              (Sum.inl X = (Sum.inl P : Fin n ⊕ Fin 0) ∨
                DirPathAvoid (chainDAG X Y hXY S hS).edge (obsSet (insert P (insert Q T))) (Sum.inl X) (Sum.inl P)) →
              (Sum.inl Y = (Sum.inl Q : Fin n ⊕ Fin 0) ∨
                DirPathAvoid (chainDAG X Y hXY S hS).edge (obsSet (insert P (insert Q T))) (Sum.inl Y) (Sum.inl Q)) →
              P = X ∧ (Q = Y ∨ (Q ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < Q → u ∉ T)) := by
            intro P Q hPQ hXP hYQ
            rcases hXP with hPX | hXP_dp
            · have hPX' : P = X := (Sum.inl.inj hPX).symm
              subst P
              refine ⟨rfl, ?_⟩
              rcases hYQ with hQY | hYQ_dp
              · exact Or.inl (Sum.inl.inj hQY).symm
              · have hYnotObs : (Sum.inl Y : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := hYQ_dp.choose_spec.2.2.1
                have hYT : Y ∉ T := fun h => hYnotObs (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
                rcases hfromY hYQ_dp with ⟨hQrem, hQprev⟩
                exact Or.inr ⟨hQrem, hYT, fun u hu huQ huT =>
                  hQprev u hu huQ (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huT)))⟩
            · -- Cannot have both `X → Y ↝ P` and `Y ↝ Q`: would violate `chain_no_jump`!
              exfalso
              rcases hfromX hXP_dp with hPY | ⟨hYav, hYP_dp⟩
              · subst P
                rcases hYQ with hQY | hYQ_dp
                · exact hPQ (Sum.inl.inj hQY)
                · exact hYQ_dp.choose_spec.2.2.1 (mem_obsSet.mpr (Finset.mem_insert_self Y _))
              · rcases hYQ with hQY | hYQ_dp
                · have hQY' : Q = Y := (Sum.inl.inj hQY).symm
                  subst Q
                  exact hYav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self Y T)))
                · rcases hfromY hYP_dp with ⟨hPrem, hPprev⟩
                  rcases hfromY hYQ_dp with ⟨hQrem, hQprev⟩
                  rcases lt_or_gt_of_ne hPQ with hlt | hgt
                  · exact hQprev P hPrem hlt (mem_obsSet.mpr (Finset.mem_insert_self P _))
                  · exact hPprev Q hQrem hgt (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self Q _)))
          refine ⟨?_, z, hzS, hzT⟩
          rcases hva_XY with rfl | rfl <;> rcases hvb_XY with rfl | rfl
          · exact absurd rfl hne_v
          · exact Or.inl (hcheck hAB ha_path hb_path)
          · have hcomm : insert A (insert B T) = insert B (insert A T) := Finset.insert_comm A B T
            rw [hcomm] at ha_path hb_path
            exact Or.inr (hcheck hAB.symm hb_path ha_path)
          · exact absurd rfl hne_v
  · rintro ⟨hopen, z, hzS, hzT⟩
    -- Helper to construct `HasConfoundingArc G P Q T` when `P = X` and `Q = Y ∨ Q ∈ rem`
    have hbuild : ∀ {P Q : Fin n}, P = X →
        (Q = Y ∨ (Q ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < Q → u ∉ T)) →
        HasConfoundingArc (chainDAG X Y hXY S hS) P Q T := by
      intro P Q hPX hQ
      subst P
      have hz_av : (Sum.inl z : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := by
        intro hmem
        have h' := mem_obsSet.mp hmem
        simp only [Finset.mem_insert] at h'
        rcases h' with rfl | rfl | hzT'
        · exact hXS hzS
        · rcases hQ with rfl | ⟨hQrem, _, _⟩
          · exact hYS hzS
          · exact (Finset.mem_sdiff.mp hQrem).2 hzS
        · exact hzT hzT'
      have hzX : (chainDAG X Y hXY S hS).edge (Sum.inl z) (Sum.inl X) := Or.inr (Or.inl ⟨hzS, Or.inl rfl⟩)
      have hzY : (chainDAG X Y hXY S hS).edge (Sum.inl z) (Sum.inl Y) := Or.inr (Or.inl ⟨hzS, Or.inr rfl⟩)
      have hX_path : DirPathAvoid (chainDAG X Y hXY S hS).edge (obsSet (insert X (insert Q T))) (Sum.inl z) (Sum.inl X) :=
        ⟨.cons (Or.inl hzX) .nil, Nat.succ_pos 0, ⟨hzX, trivial⟩, hz_av, trivial⟩
      refine ⟨Sum.inl z, hX_path, ?_⟩
      rcases hQ with hQY | ⟨hQrem, hYT, hQprev⟩
      · subst Q
        exact ⟨.cons (Or.inl hzY) .nil, Nat.succ_pos 0, ⟨hzY, trivial⟩, hz_av, trivial⟩
      · have hQ_neY : Q ≠ Y := (mem_otherVerts.mp (Finset.mem_sdiff.mp hQrem).1).2
        have hY_av : (Sum.inl Y : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := by
          intro hmem
          have h' := mem_obsSet.mp hmem
          simp only [Finset.mem_insert] at h'
          rcases h' with hYX | hYQ | hYT'
          · exact hXY hYX.symm
          · exact hQ_neY hYQ.symm
          · exact hYT hYT'
        have hprev_av : ∀ u ∈ chainRem X Y S, u < Q → (Sum.inl u : Fin n ⊕ Fin 0) ∉ obsSet (insert X (insert Q T)) := by
          intro u hu huQ hmem
          have h' := mem_obsSet.mp hmem
          simp only [Finset.mem_insert] at h'
          rcases h' with rfl | rfl | huT
          · exact (mem_otherVerts.mp (Finset.mem_sdiff.mp hu).1).1 rfl
          · exact lt_irrefl _ huQ
          · exact hQprev u hu huQ huT
        rcases chain_reaches_rem_avoid X Y (hXY := hXY) (hS := hS) hQrem hY_av hprev_av with
          ⟨wp, hlp, hfp, _, hip⟩
        refine ⟨.cons (Or.inl hzY) wp, Nat.succ_pos _, ⟨hzY, hfp⟩, hz_av, ?_⟩
        cases wp with
        | nil => exact absurd hlp (Nat.lt_irrefl 0)
        | cons _ _ => exact ⟨hY_av, hip⟩
    rcases hopen with ⟨hAX, hB⟩ | ⟨hBX, hA⟩
    · exact hbuild hAX hB
    · rw [hasConfoundingArc_symm]; exact hbuild hBX hA

/-- Lemma L4.1(2): `A(X, Y; chainDAG S) = {S}`. -/
lemma chainDAG_valid_iff {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    (S' : Finset (Fin n)) :
    IsValidAdjSet (chainDAG X Y hXY S hS) X Y S' ↔ S' = S := by
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  constructor
  · intro hvalid
    apply Finset.Subset.antisymm
    · -- `S' ⊆ S`: every `v ∈ rem S` lies in `forb(X, Y)` (since `Y ∈ cn` and `Y ↝ v`).
      intro v hv
      have hvO : v ∈ otherVerts X Y := mem_otherVerts.mpr
        ⟨fun h => hvalid.1 (h ▸ hv), fun h => hvalid.2.1 (h ▸ hv)⟩
      by_contra hvnotS
      have hvrem : v ∈ chainRem X Y S := Finset.mem_sdiff.mpr ⟨hvO, hvnotS⟩
      have hYcn : (Sum.inl Y : Fin n ⊕ Fin 0) ∈ cn (chainDAG X Y hXY S hS) X Y :=
        ⟨fun h => hXY (Sum.inl.inj h).symm,
         Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
         Relation.ReflTransGen.refl⟩
      rcases chain_reaches_rem_avoid X Y (hXY := hXY) (hS := hS) (Avoid := ∅) hvrem (by simp) (by simp) with
        ⟨wp, _, hfp, _, _⟩
      exact hvalid.2.2.1 v hv ⟨Sum.inl Y, hYcn, DAGWalk.allFwd_reaches hfp⟩
    · -- `S ⊆ S'`: each `z ∈ S` forms `X ← z → Y` in `pbdRel`.
      intro z hz
      by_contra hznot
      have hzX_pbd : pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl z) (Sum.inl X) :=
        ⟨Or.inr (Or.inl ⟨hz, Or.inl rfl⟩), fun h => hXS (Sum.inl.inj h.1 ▸ hz)⟩
      have hzY_pbd : pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl z) (Sum.inl Y) :=
        ⟨Or.inr (Or.inl ⟨hz, Or.inr rfl⟩), fun h => hXS (Sum.inl.inj h.1 ▸ hz)⟩
      let w : DAGWalk (pbdRel (chainDAG X Y hXY S hS) X Y) (Sum.inl X) (Sum.inl Y) :=
        .cons (Or.inr hzX_pbd) (.cons (Or.inl hzY_pbd) .nil)
      have hsimp : w.IsSimple := by
        have hzX : z ≠ X := fun h => hXS (h ▸ hz)
        have hzY : z ≠ Y := fun h => hYS (h ▸ hz)
        simp [w, DAGWalk.IsSimple, DAGWalk.support, hzY, hXY, hzX.symm]
      have hopen : IsAncOpen (pbdRel (chainDAG X Y hXY S hS) X Y) (obsSet S') w := by
        dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
        have hnc : ¬ (pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl X) (Sum.inl z) ∧
            pbdRel (chainDAG X Y hXY S hS) X Y (Sum.inl Y) (Sum.inl z)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) hzX_pbd hc.1
        rw [if_neg hnc]
        exact ⟨by simp [obsSet, hznot], trivial⟩
      exact hvalid.2.2.2 w hsimp hopen
  · intro hEq
    subst S'
    have hndesc : ∀ v ∈ S, v ∉ descXY (chainDAG X Y hXY S hS) X Y := by
      intro v hv hdv
      rw [chainDAG_descXY] at hdv
      rcases hdv with rfl | rfl | hvrem
      · exact hXS hv
      · exact hYS hv
      · exact (Finset.mem_sdiff.mp hvrem).2 hv
    rw [district_criterion _ hXY (chainDAG_no_Y_to_X X Y hXY S hS) hndesc]
    intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with hXY' | ⟨v, hde, _⟩
    · exact hXY hXY'
    · rcases (chainDAG_hasConfoundingArc_iff X Y hde.2.2.1 _).mp hde.2.2.2 with ⟨_, z, hzS, hznot⟩
      apply hznot
      have hneX : z ≠ X := fun h => hXS (h ▸ hzS)
      have hneY : z ≠ Y := fun h => hYS (h ▸ hzS)
      -- Wait: `z` could equal `v`! If `z = v`, then `v ∈ S`, which makes `ChainPairOpen X v ...` FALSE!
      -- Let's use `ChainPairOpen` to get `v = Y ∨ v ∈ rem S`, hence `v ∉ S`!
      rcases (chainDAG_hasConfoundingArc_iff X Y hde.2.2.1 _).mp hde.2.2.2 with ⟨hopen, _⟩
      have hv_notS : v ∉ S := by
        rcases hopen with ⟨_, rfl | ⟨hvrem, _, _⟩⟩ | ⟨hvX, _⟩
        · exact hYS
        · exact (Finset.mem_sdiff.mp hvrem).2
        · exact hvX ▸ hXS
      exact Finset.mem_erase.mpr ⟨fun h => hv_notS (h ▸ hzS),
        Finset.mem_erase.mpr ⟨hneX, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)⟩⟩

/-- Lemma L4.1(3): Every query on `chainDAG S` has `|L*(q)| = 1` with unique set `P* ⊆ S`. -/
lemma chainDAG_minPrimarySets {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    (q : Query n) :
    ∃ P : Finset (Fin n), P ⊆ S ∧ MinPrimarySets (chainDAG X Y hXY S hS) X Y q = {P} := by
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  -- Any admissible `C` is disjoint from `{X, Y} ∪ rem S`, so `ChainPairOpen` is invariant under `q.cond ∪ C`!
  have hopen_inv : ∀ C : Finset (Fin n),
      Disjoint C (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY (chainDAG X Y hXY S hS) X Y))) →
      (ChainPairOpen X Y S q.pair.fst q.pair.snd (q.cond ∪ C) ↔
        ChainPairOpen X Y S q.pair.fst q.pair.snd q.cond) := by
    intro C hdisj
    have hC_noDesc : ∀ v : Fin n, v = Y ∨ v ∈ chainRem X Y S → v ∉ C := by
      intro v hv hvC
      have hdv : v ∈ descXY (chainDAG X Y hXY S hS) X Y :=
        (chainDAG_descXY X Y v).mpr (Or.inr hv)
      exact Finset.disjoint_left.mp hdisj hvC
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hdv)))
    have hY_iff : Y ∉ q.cond ∪ C ↔ Y ∉ q.cond := by
      simp [Finset.mem_union, hC_noDesc Y (Or.inl rfl)]
    have hrem_iff : ∀ u ∈ chainRem X Y S, (u ∉ q.cond ∪ C ↔ u ∉ q.cond) := fun u hu => by
      simp [Finset.mem_union, hC_noDesc u (Or.inr hu)]
    unfold ChainPairOpen
    constructor
    · rintro (⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩ | ⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩)
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr ⟨hr, hY_iff.mp hYT, fun u hu huB => (hrem_iff u hu).mp (hpr u hu huB)⟩⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr ⟨hr, hY_iff.mp hYT, fun u hu huA => (hrem_iff u hu).mp (hpr u hu huA)⟩⟩
    · rintro (⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩ | ⟨h1, h2 | ⟨hr, hYT, hpr⟩⟩)
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr ⟨hr, hY_iff.mpr hYT, fun u hu huB => (hrem_iff u hu).mpr (hpr u hu huB)⟩⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr ⟨hr, hY_iff.mpr hYT, fun u hu huA => (hrem_iff u hu).mpr (hpr u hu huA)⟩⟩
  by_cases hop : ChainPairOpen X Y S q.pair.fst q.pair.snd q.cond
  · -- Unique minimal blocker is `P := S \ q.cond`
    set P := S \ q.cond
    refine ⟨P, Finset.sdiff_subset, ?_⟩
    have hP_not_ends : q.pair.fst ∉ S ∧ q.pair.snd ∉ S := by
      rcases hop with ⟨rfl, rfl | ⟨hr, _, _⟩⟩ | ⟨rfl, rfl | ⟨hr, _, _⟩⟩
      · exact ⟨hXS, hYS⟩
      · exact ⟨hXS, (Finset.mem_sdiff.mp hr).2⟩
      · exact ⟨hYS, hXS⟩
      · exact ⟨(Finset.mem_sdiff.mp hr).2, hXS⟩
    have hP_adm : IsAdmissibleBlocker (chainDAG X Y hXY S hS) X Y q P := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv hbad
        rw [Finset.mem_sdiff] at hv
        simp only [Finset.mem_insert, Finset.mem_union] at hbad
        rcases hbad with rfl | rfl | hvT | hdv
        · exact hP_not_ends.1 hv.1
        · exact hP_not_ends.2 hv.1
        · exact hv.2 hvT
        · rw [chainDAG_descXY] at hdv
          rcases hdv with rfl | rfl | hvrem
          · exact hXS hv.1
          · exact hYS hv.1
          · exact (Finset.mem_sdiff.mp hvrem).2 hv.1
      · rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt)]
        rintro ⟨_, z, hzS, hznot⟩
        apply hznot
        by_cases hzT : z ∈ q.cond
        · exact Finset.mem_union_left _ hzT
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzS, hzT⟩)
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨hC_adm, hC_min⟩
      have hP_sub_C : P ⊆ C := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        by_contra hzC
        apply hC_adm.2
        rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt)]
        exact ⟨(hopen_inv C hC_adm.1).mpr hop, z, hz.1, by simp [hz.2, hzC]⟩
      by_contra hne
      exact hC_min P (Finset.ssubset_iff_subset_ne.mpr ⟨hP_sub_C, Ne.symm hne⟩) hP_adm
    · rintro rfl
      refine ⟨hP_adm, fun C' hss hC' => ?_⟩
      have hP_sub : P ⊆ C' := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        by_contra hzC'
        apply hC'.2
        rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt)]
        exact ⟨(hopen_inv C' hC'.1).mpr hop, z, hz.1, by simp [hz.2, hzC']⟩
      exact hss.2 hP_sub
  · -- `∅` is admissible blocking, so `MinPrimarySets = {∅}`
    refine ⟨∅, Finset.empty_subset S, ?_⟩
    have h0_adm : IsAdmissibleBlocker (chainDAG X Y hXY S hS) X Y q ∅ := by
      refine ⟨Finset.disjoint_empty_left _, ?_⟩
      rw [chainDAG_hasConfoundingArc_iff X Y (ne_of_lt q.pair.hlt), Finset.union_empty]
      exact fun h => hop h.1
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmin⟩
      by_contra hne
      exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0_adm
    · rintro rfl
      exact ⟨h0_adm, fun C' hss => absurd hss (Finset.not_ssubset_empty C')⟩

/-- Lemma L4.1(2,4) for `unadjChainDAG`: `A = ∅` and `|L*(q)| ≤ 1` for every query `q`. -/
lemma unadjChainDAG_not_adjustable (hXY : X ≠ Y) :
    ¬ ∃ S : Finset (Fin n), IsValidAdjSet (unadjChainDAG X Y hXY) X Y S := by
  rintro ⟨S, hS⟩
  have h0X : pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inr 0) (Sum.inl X) :=
    ⟨Or.inl rfl, fun h => by cases h.1⟩
  have h0Y : pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inr 0) (Sum.inl Y) :=
    ⟨Or.inr rfl, fun h => by cases h.1⟩
  let w : DAGWalk (pbdRel (unadjChainDAG X Y hXY) X Y) (Sum.inl X) (Sum.inl Y) :=
    .cons (Or.inr h0X) (.cons (Or.inl h0Y) .nil)
  have hsimp : w.IsSimple := by
    simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY]
  have hopen : IsAncOpen (pbdRel (unadjChainDAG X Y hXY) X Y) (obsSet S) w := by
    dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
    have hnc : ¬ (pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inl X) (Sum.inr 0) ∧
        pbdRel (unadjChainDAG X Y hXY) X Y (Sum.inl Y) (Sum.inr 0)) :=
      fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) h0X hc.1
    rw [if_neg hnc]
    exact ⟨inr_not_mem_obsSet, trivial⟩
  exact hS.2.2.2 w hsimp hopen

lemma unadjChainDAG_minPrimarySets_card_le_one (hXY : X ≠ Y) (q : Query n) :
    (MinPrimarySets (unadjChainDAG X Y hXY) X Y q).card ≤ 1 := by
  -- Every observed vertex in `unadjChainDAG` lies in `descXY`!
  -- Wait: `X → Y → w₁ → ... → w_{n-2}`, so EVERY `v : Fin n` is in `descXY (unadjChainDAG X Y hXY) X Y`!
  -- Therefore the ONLY admissible candidate `C` is `C = ∅`, so `MinPrimarySets ⊆ {∅}`!
  have hall_desc : ∀ v : Fin n, v ∈ descXY (unadjChainDAG X Y hXY) X Y := by
    intro v
    rw [mem_descXY]
    by_cases hvX : v = X
    · subst hvX; exact Or.inl Relation.ReflTransGen.refl
    · by_cases hvY : v = Y
      · subst hvY; exact Or.inr Relation.ReflTransGen.refl
      · have hvrem : v ∈ chainRem X Y ∅ := Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨hvX, hvY⟩, by simp⟩
        rcases chain_reaches_rem_avoid X Y (hXY := hXY) (S := ∅) (hS := Finset.empty_subset _)
          (Avoid := ∅) hvrem (by simp) (by simp) with ⟨wp, _, hfp, _, _⟩
        have hreach0 := DAGWalk.allFwd_reaches hfp
        -- Lift `chainDAG ∅` edges to `unadjChainDAG` observed edges!
        have hlift : ∀ {u w : Fin n},
            Reaches (chainDAG X Y hXY ∅ (Finset.empty_subset _)).edge (Sum.inl u) (Sum.inl w) →
            Reaches (unadjChainDAG X Y hXY).edge (Sum.inl u) (Sum.inl w) := by
          intro u w hr
          suffices ∀ {a b : Fin n ⊕ Fin 0},
              Reaches (chainDAG X Y hXY ∅ (Finset.empty_subset _)).edge a b →
              Reaches (unadjChainDAG X Y hXY).edge (Sum.map id Fin.elim0 a) (Sum.map id Fin.elim0 b) from
            this hr
          intro a b hr'
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | @tail x y _ hst ih =>
            apply ih.tail
            cases x with
            | inr i => exact Fin.elim0 i
            | inl ux =>
              cases y with
              | inr j => exact Fin.elim0 j
              | inl uy =>
                rcases hst with h1 | ⟨hmem, _⟩ | h3 | h4
                · exact Or.inl h1
                · simp at hmem
                · exact Or.inr (Or.inl h3)
                · exact Or.inr (Or.inr h4)
        exact Or.inr (hlift hreach0)
  have hsub : MinPrimarySets (unadjChainDAG X Y hXY) X Y q ⊆ {∅} := by
    intro C hC
    rw [Finset.mem_singleton]
    have hdisj := ((mem_minPrimarySets _ X Y).mp hC).1.1
    apply Finset.eq_empty_of_forall_notMem
    intro v hvC
    exact Finset.disjoint_left.mp hdisj hvC
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hall_desc v))))
  calc (MinPrimarySets (unadjChainDAG X Y hXY) X Y q).card
      ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton ∅

end ChainFamily

/-! ### Theorem A: Sharp Model (ii) `δ ≥ 1` Impossibility & Exact `n = 2` Split -/

/-- Exact subset count `K(n, δ) = ∑_{r ≤ min(⌊δ⌋, n - 2)} C(n - 2, r)` for Interp. A lower bound. -/
noncomputable def subsetBallCard (n : ℕ) (δ : ℝ) : ℕ :=
  ∑ r ∈ Finset.range (min (Nat.floor δ) (n - 2) + 1), (n - 2).choose r

lemma subsetBallCard_ge (hn : 3 ≤ n) {δ : ℝ} (hδ : 1 ≤ δ) :
    n - 1 ≤ subsetBallCard n δ := by
  unfold subsetBallCard
  have hfl : 1 ≤ Nat.floor δ := Nat.le_floor (by exact_mod_cast hδ)
  have hmin : 1 ≤ min (Nat.floor δ) (n - 2) := le_min hfl (by omega)
  have hsub : Finset.range 2 ⊆ Finset.range (min (Nat.floor δ) (n - 2) + 1) :=
    Finset.range_mono (by omega)
  have h2 : ∑ r ∈ Finset.range 2, (n - 2).choose r = n - 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right]
    omega
  calc n - 1 = ∑ r ∈ Finset.range 2, (n - 2).choose r := h2.symm
    _ ≤ ∑ r ∈ Finset.range (min (Nat.floor δ) (n - 2) + 1), (n - 2).choose r :=
      Finset.sum_le_sum_of_subset (f := fun r => (n - 2).choose r) hsub

/-- Theorem A(1a): Model (ii-det) & (ii-prob) impossibility for `δ ≥ 1` under Interp. B (`familySet`),
for ALL `n ≥ 2` (exact `η ≥ 1 - 1 / (2^(n-2) + 1)`, matching Prop B0!). -/
theorem model2_delta_ge_one_familySet {n : ℕ} (_hn : 2 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)
    {δ η : ℝ} (hδ : 1 ≤ δ) {B : ℕ}
    (hach : AchievableModel2Det .familySet n X Y δ η B) :
    1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η := by
  rcases hach with ⟨π, hπ⟩
  -- Constant kernel returning `∅` on every query
  let N₀ : NoiseKernel (Query n) (Answer n .familySet) :=
    memNoise (fun _ => PMF_fin.dirac ∅)
  -- Index set: `Option { S : Finset (Fin n) // S ⊆ otherVerts X Y }` of size `2^(n-2) + 1`
  set s : Finset (Option (Finset (Fin n))) := insert none ((otherVerts X Y).powerset.image some)
  have hcard : s.card = 2 ^ (n - 2) + 1 := by
    have hnone : (none : Option (Finset (Fin n))) ∉ (otherVerts X Y).powerset.image some := by simp
    rw [Finset.card_insert_of_notMem hnone,
        Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_powerset, card_otherVerts hXY]
  let E : Option (Finset (Fin n)) → Output n → Prop := fun idx out =>
    match idx with
    | none => Correct (unadjChainDAG X Y hXY) X Y out
    | some S => if hS : S ⊆ otherVerts X Y then Correct (chainDAG X Y hXY S hS) X Y out else False
  have hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out) := by
    intro i hi j hj hne out ⟨hi_ok, hj_ok⟩
    cases i with
    | none =>
      cases j with
      | none => exact hne rfl
      | some S =>
        have hS : S ⊆ otherVerts X Y := by
          simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hj
          rcases hj with h | ⟨S', hS', heq⟩
          · cases h
          · exact (Option.some.inj heq) ▸ hS'
        dsimp only [E] at hi_ok hj_ok
        rw [dif_pos hS] at hj_ok
        have hnone_out : out = none := by
          rcases hi_ok with ⟨hA, _⟩ | ⟨_, h⟩
          · exact absurd hA (unadjChainDAG_not_adjustable X Y hXY)
          · exact h
        rcases hj_ok with ⟨_, S', _, hsome⟩ | ⟨hnA, _⟩
        · rw [hnone_out] at hsome; cases hsome
        · exact hnA ⟨S, (chainDAG_valid_iff X Y S).mpr rfl⟩
    | some S₁ =>
      have hS₁ : S₁ ⊆ otherVerts X Y := by
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hi
        rcases hi with h | ⟨S', hS', heq⟩
        · cases h
        · exact (Option.some.inj heq) ▸ hS'
      cases j with
      | none =>
        dsimp only [E] at hi_ok hj_ok
        rw [dif_pos hS₁] at hi_ok
        have hnone_out : out = none := by
          rcases hj_ok with ⟨hA, _⟩ | ⟨_, h⟩
          · exact absurd hA (unadjChainDAG_not_adjustable X Y hXY)
          · exact h
        rcases hi_ok with ⟨_, S', _, hsome⟩ | ⟨hnA, _⟩
        · rw [hnone_out] at hsome; cases hsome
        · exact hnA ⟨S₁, (chainDAG_valid_iff X Y S₁).mpr rfl⟩
      | some S₂ =>
        have hS₂ : S₂ ⊆ otherVerts X Y := by
          simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hj
          rcases hj with h | ⟨S', hS', heq⟩
          · cases h
          · exact (Option.some.inj heq) ▸ hS'
        dsimp only [E] at hi_ok hj_ok
        rw [dif_pos hS₁] at hi_ok
        rw [dif_pos hS₂] at hj_ok
        rcases hi_ok with ⟨_, S₁', hV₁, hout₁⟩ | ⟨hnA, _⟩
        · rcases hj_ok with ⟨_, S₂', hV₂, hout₂⟩ | ⟨hnA, _⟩
          · rw [(chainDAG_valid_iff X Y S₁').mp hV₁] at hout₁
            rw [(chainDAG_valid_iff X Y S₂').mp hV₂] at hout₂
            rw [hout₁] at hout₂
            exact hne hout₂
          · exact hnA ⟨S₂, (chainDAG_valid_iff X Y S₂).mpr rfl⟩
        · exact hnA ⟨S₁, (chainDAG_valid_iff X Y S₁).mpr rfl⟩
  have hwin : ∀ i ∈ s, 1 - η ≤ evalRand π N₀ (E i) := by
    intro i hi
    cases i with
    | none =>
      dsimp only [E]
      apply hπ 1 (unadjChainDAG X Y hXY) (unadjChainDAG_no_Y_to_X X Y hXY)
        (MinPrimarySets (unadjChainDAG X Y hXY) X Y) (fun _ => rfl) N₀
      intro hist q
      have hwd : WithinDist .familySet ∅ (MinPrimarySets (unadjChainDAG X Y hXY) X Y q) δ := by
        dsimp [WithinDist]
        rw [← Finset.bot_eq_empty, bot_symmDiff]
        have hc : ((MinPrimarySets (unadjChainDAG X Y hXY) X Y q).card : ℝ) ≤ 1 := by
          exact_mod_cast unadjChainDAG_minPrimarySets_card_le_one X Y hXY q
        linarith
      calc (∑ a : Finset (Finset (Fin n)),
              if ¬ WithinDist .familySet a (MinPrimarySets (unadjChainDAG X Y hXY) X Y q) δ
              then (N₀ hist q).prob a else 0)
          = 0 := Finset.sum_eq_zero (fun a _ => by
            dsimp [N₀, memNoise, PMF_fin.dirac]
            by_cases ha : a = ∅
            · subst ha; simp [hwd]
            · simp [ha])
        _ ≤ 0 := le_rfl
    | some S =>
      have hS : S ⊆ otherVerts X Y := by
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_powerset] at hi
        rcases hi with h | ⟨S', hS', heq⟩
        · cases h
        · exact (Option.some.inj heq) ▸ hS'
      dsimp only [E]
      simp only [dif_pos hS]
      apply hπ 0 (chainDAG X Y hXY S hS) (chainDAG_no_Y_to_X X Y hXY S hS)
        (MinPrimarySets (chainDAG X Y hXY S hS) X Y) (fun _ => rfl) N₀
      intro hist q
      rcases chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q with ⟨P, _, hL⟩
      have hwd : WithinDist .familySet ∅ (MinPrimarySets (chainDAG X Y hXY S hS) X Y q) δ := by
        dsimp [WithinDist]
        rw [← Finset.bot_eq_empty, bot_symmDiff, hL, Finset.card_singleton]
        simpa using hδ
      calc (∑ a : Finset (Finset (Fin n)),
              if ¬ WithinDist .familySet a (MinPrimarySets (chainDAG X Y hXY S hS) X Y q) δ
              then (N₀ hist q).prob a else 0)
          = 0 := Finset.sum_eq_zero (fun a _ => by
            dsimp [N₀, memNoise, PMF_fin.dirac]
            by_cases ha : a = ∅
            · subst ha; simp [hwd]
            · simp [ha])
        _ ≤ 0 := le_rfl
  have hne : s.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
  have hlb := pigeonhole_lower_bound s hne E hdisj π N₀ hwin
  rwa [hcard] at hlb

/-- Theorem A(1b): Model (ii-det) & (ii-prob) impossibility for `δ ≥ 1` under Interp. A (`singleSet`)
for all `n ≥ 3`: `η ≥ 1 - 1 / K(n, δ) ≥ 1 - 1/(n-1) ≥ 1/2`. -/
theorem model2_delta_ge_one_singleSet {n : ℕ} (_hn : 3 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)
    {δ η : ℝ} (hδ : 1 ≤ δ) {B : ℕ}
    (hach : AchievableModel2Det .singleSet n X Y δ η B) :
    1 - (subsetBallCard n δ : ℝ)⁻¹ ≤ η := by
  rcases hach with ⟨π, hπ⟩
  let N₀ : NoiseKernel (Query n) (Answer n .singleSet) :=
    memNoise (fun _ => PMF_fin.dirac (some ∅))
  set kmax := min (Nat.floor δ) (n - 2)
  set s : Finset (Finset (Fin n)) := (otherVerts X Y).powerset.filter (fun S => S.card ≤ kmax)
  have hs_card : s.card = subsetBallCard n δ := by
    have hdisj_part : s = (Finset.range (kmax + 1)).biUnion (fun r => (otherVerts X Y).powersetCard r) := by
      ext S
      simp only [s, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro ⟨hsub, hle⟩; exact ⟨S.card, by omega, hsub, rfl⟩
      · rintro ⟨r, hr, hsub, rfl⟩; exact ⟨hsub, by omega⟩
    rw [hdisj_part, Finset.card_biUnion]
    · unfold subsetBallCard
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.card_powersetCard, card_otherVerts hXY]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  let E : Finset (Fin n) → Output n → Prop := fun S out =>
    if hS : S ⊆ otherVerts X Y then Correct (chainDAG X Y hXY S hS) X Y out else False
  have hdisj : ∀ S₁ ∈ s, ∀ S₂ ∈ s, S₁ ≠ S₂ → ∀ out, ¬ (E S₁ out ∧ E S₂ out) := by
    intro S₁ h1 S₂ h2 hne out ⟨ho1, ho2⟩
    have hS₁ : S₁ ⊆ otherVerts X Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have hS₂ : S₂ ⊆ otherVerts X Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    dsimp only [E] at ho1 ho2
    rw [dif_pos hS₁] at ho1
    rw [dif_pos hS₂] at ho2
    rcases ho1 with ⟨_, S₁', hV₁, hout₁⟩ | ⟨hnA, _⟩
    · rcases ho2 with ⟨_, S₂', hV₂, hout₂⟩ | ⟨hnA, _⟩
      · rw [(chainDAG_valid_iff X Y S₁').mp hV₁] at hout₁
        rw [(chainDAG_valid_iff X Y S₂').mp hV₂] at hout₂
        rw [hout₁] at hout₂
        exact hne (Option.some.inj hout₂)
      · exact hnA ⟨S₂, (chainDAG_valid_iff X Y S₂).mpr rfl⟩
    · exact hnA ⟨S₁, (chainDAG_valid_iff X Y S₁).mpr rfl⟩
  have hwin : ∀ S ∈ s, 1 - η ≤ evalRand π N₀ (E S) := by
    intro S hSm
    have hS : S ⊆ otherVerts X Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
    have hScard : S.card ≤ kmax := (Finset.mem_filter.mp hSm).2
    dsimp only [E]
    simp only [dif_pos hS]
    let O : Query n → Answer n .singleSet := fun q =>
      some (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose
    have hO : IsValidOracle .singleSet (chainDAG X Y hXY S hS) X Y O := by
      intro q
      dsimp [O]
      set P := (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose
      have hL := (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose_spec.2
      change P ∈ MinPrimarySets (chainDAG X Y hXY S hS) X Y q
      rw [hL]
      exact Finset.mem_singleton_self P
    apply hπ 0 (chainDAG X Y hXY S hS) (chainDAG_no_Y_to_X X Y hXY S hS) O hO N₀
    intro hist q
    have hPsub : (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose ⊆ S :=
      (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose_spec.1
    have hwd : WithinDist .singleSet (some ∅) (O q) δ := by
      dsimp [WithinDist, O]
      rw [← Finset.bot_eq_empty, bot_symmDiff]
      have h1 : ((chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose.card : ℝ) ≤ (Nat.floor δ : ℝ) := by
        have hnat : (chainDAG_minPrimarySets X Y (hXY := hXY) (hS := hS) q).choose.card ≤ Nat.floor δ :=
          le_trans (Finset.card_le_card hPsub) (le_trans hScard (min_le_left _ _))
        exact_mod_cast hnat
      exact le_trans h1 (Nat.floor_le (by linarith))
    calc (∑ a : Answer n .singleSet, if ¬ WithinDist .singleSet a (O q) δ then (N₀ hist q).prob a else 0)
        = 0 := Finset.sum_eq_zero (fun a _ => by
          dsimp [N₀, memNoise, PMF_fin.dirac]
          by_cases ha : a = some ∅
          · subst ha; simp [hwd]
          · simp [ha])
      _ ≤ 0 := le_rfl
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le _⟩⟩
  have hlb := pigeonhole_lower_bound s hne E hdisj π N₀ hwin
  rwa [hs_card] at hlb

/-- Monotonicity: Model (ii-prob) achievability implies Model (ii-det) achievability (for any `ε ≥ 0`). -/
lemma achievableModel2Det_of_prob {mode : OracleMode} {n : ℕ} {X Y : Fin n}
    {δ ε η : ℝ} (hε0 : 0 ≤ ε) {B : ℕ}
    (h : AchievableModel2Prob mode n X Y δ ε η B) :
    AchievableModel2Det mode n X Y δ η B := by
  rcases h with ⟨π, hπ⟩
  exact ⟨π, fun m G hno O hO N hN => hπ m G hno O hO N (fun hist q => le_trans (hN hist q) hε0)⟩

/-- Monotonicity: Model (ii-prob) achievability implies Model (i) achievability (for any `δ ≥ 0`). -/
lemma achievableModel1_of_model2Prob {mode : OracleMode} {n : ℕ} {X Y : Fin n}
    {δ ε η : ℝ} (hδ0 : 0 ≤ δ) {B : ℕ}
    (h : AchievableModel2Prob mode n X Y δ ε η B) :
    AchievableModel1 mode n X Y ε η B := by
  rcases h with ⟨π, hπ⟩
  refine ⟨π, fun m G hno O hO N hN => hπ m G hno O hO N ?_⟩
  intro hist q
  have hself : WithinDist mode (O q) (O q) δ := by
    cases mode with
    | singleSet =>
      cases O q with
      | none => exact hδ0
      | some C => simp [WithinDist, symmDiff_self, hδ0]
    | familySet => simp [WithinDist, symmDiff_self, hδ0]
  calc (∑ a : Answer n mode, if ¬ WithinDist mode a (O q) δ then (N hist q).prob a else 0)
      ≤ ∑ a : Answer n mode, if a ≠ O q then (N hist q).prob a else 0 := by
        apply Finset.sum_le_sum; intro a _
        by_cases h1 : WithinDist mode a (O q) δ
        · simp only [h1, not_true_eq_false, ite_false]; split_ifs <;> [exact (N hist q).nonneg a; exact le_rfl]
        · have hne : a ≠ O q := fun heq => h1 (heq ▸ hself)
          simp [h1, hne]
    _ = 1 - (N hist q).prob (O q) := (N hist q).sum_ne_eq_one_sub (O q)
    _ ≤ ε := hN hist q

/-- Theorem A(2): Sharp `n = 2` Interp. A (`singleSet`) split for ALL `δ ≥ 0`:
Model (ii-det) is solvable in `B = 1` with `η = 0`, and Model (ii-prob) collapses to Model (i). -/
theorem n2_singleSet_model2Det_achievable {X Y : Fin 2} (hXY : X ≠ Y) {δ : ℝ} (_hδ0 : 0 ≤ δ) :
    AchievableModel2Det .singleSet 2 X Y δ 0 1 := by
  let p₀ : Pair 2 := if h : X < Y then ⟨X, Y, h⟩ else ⟨Y, X, lt_of_le_of_ne (not_lt.mp h) hXY.symm⟩
  let q₀ : Query 2 := ⟨p₀, ∅, by simp, by simp⟩
  let outOf : Answer 2 .singleSet → Output 2 := Option.map (fun _ => ∅)
  let P : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2) :=
    .ask q₀ (fun r => .halt (outOf r))
  refine ⟨RandProtocol.ofDet P (fun _ => trivial), ?_⟩
  intro m G hnoYX O hO N hN
  rw [evalRand_ofDet]
  have hXY_p₀ : (p₀.fst = X ∧ p₀.snd = Y) ∨ (p₀.fst = Y ∧ p₀.snd = X) := by
    dsimp [p₀]; split_ifs with h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  -- For `n = 2`, every `v : Fin 2` is `X` or `Y`, so `descXY = Finset.univ` and `AdjustVLT = ∅`!
  have hall_XY : ∀ v : Fin 2, v = X ∨ v = Y := by
    intro v; omega
  have hZ_empty : AdjustVLT G X Y = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hnd := (Finset.mem_filter.mp hv).2.2
    rcases hall_XY v with hvX | hvY
    · rw [hvX] at hnd; exact hnd ⟨Sum.inl X, Or.inl rfl, Relation.ReflTransGen.refl⟩
    · rw [hvY] at hnd; exact hnd ⟨Sum.inl Y, Or.inr rfl, Relation.ReflTransGen.refl⟩
  have hvalid0 : (∃ S : Finset (Fin 2), IsValidAdjSet G X Y S) ↔ IsValidAdjSet G X Y ∅ := by
    rw [adjustVLT_complete G hXY hnoYX, hZ_empty]
  have hvalid_arc : IsValidAdjSet G X Y ∅ ↔ ¬ HasConfoundingArc G p₀.fst p₀.snd ∅ := by
    rw [district_criterion G hXY hnoYX (fun _ h => absurd h (Finset.notMem_empty _))]
    have hSbar_erase : ((insert X (insert Y (∅ : Finset (Fin 2)))).erase X).erase Y = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      simp only [Finset.mem_erase] at hv
      rcases hall_XY v with rfl | rfl
      · exact hv.2.1 rfl
      · exact hv.1 rfl
    have harc_iff : HasConfoundingArc G X Y ∅ ↔ HasConfoundingArc G p₀.fst p₀.snd ∅ := by
      rcases hXY_p₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, hasConfoundingArc_symm]
    rw [← harc_iff]
    constructor
    · intro hnoreach harc
      apply hnoreach
      apply Relation.ReflTransGen.single
      refine ⟨Finset.mem_insert_self X _, Finset.mem_insert_of_mem (Finset.mem_insert_self Y _), hXY, ?_⟩
      rwa [hSbar_erase]
    · intro hnoarc hreach
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨v, hde, _⟩
      · exact hXY heq
      · rcases hall_XY v with hv | hv
        · subst v; exact hde.2.2.1 rfl
        · subst v; have h := hde.2.2.2; rw [hSbar_erase] at h; exact hnoarc h
  -- Show `O q₀ = none ↔ ¬ IsValidAdjSet G X Y ∅`
  have hO_iff : O q₀ = none ↔ ¬ IsValidAdjSet G X Y ∅ := by
    have hOq := hO q₀
    have hdesc_all : ∀ v : Fin 2, v ∈ descXY G X Y := by
      intro v; rw [mem_descXY]
      rcases hall_XY v with rfl | rfl
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
    rw [hvalid_arc, not_not]
    cases hval : O q₀ with
    | none =>
      rw [hval] at hOq
      simp only [true_iff]
      by_contra hnoarc
      have h0adm : IsAdmissibleBlocker G X Y q₀ ∅ :=
        ⟨Finset.disjoint_empty_left _, by simpa [q₀] using hnoarc⟩
      rcases exists_minPrimary_of_admissible G X Y h0adm with ⟨C, hC, _⟩
      rw [hOq] at hC; exact Finset.notMem_empty C hC
    | some C =>
      rw [hval] at hOq
      have hC0 : C = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hvC
        exact Finset.disjoint_left.mp ((mem_minPrimarySets G X Y).mp hOq).1.1 hvC
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hdesc_all v))))
      subst hC0
      have hnoarc : ¬ HasConfoundingArc G p₀.fst p₀.snd ∅ := by
        simpa [q₀] using ((mem_minPrimarySets G X Y).mp hOq).1.2
      simp [hnoarc]
  -- Under `ObeysModel2Det`, every `a` with `prob a > 0` has `WithinDist .singleSet a (O q₀) δ`,
  -- hence `a = none ↔ O q₀ = none`, so `P` is 100% correct!
  have hprob_zero : ∀ a : Answer 2 .singleSet, ¬ WithinDist .singleSet a (O q₀) δ → (N [] q₀).prob a = 0 := by
    intro a hnw
    have hle := hN [] q₀
    have hsingle : (if ¬ WithinDist .singleSet a (O q₀) δ then (N [] q₀).prob a else 0) ≤
        ∑ x : Answer 2 .singleSet, if ¬ WithinDist .singleSet x (O q₀) δ then (N [] q₀).prob x else 0 :=
      Finset.single_le_sum (f := fun x => if ¬ WithinDist .singleSet x (O q₀) δ then (N [] q₀).prob x else 0)
        (fun x _ => by dsimp only; split_ifs <;> [exact le_rfl; exact (N [] q₀).nonneg x]) (Finset.mem_univ a)
    rw [if_pos hnw] at hsingle
    exact le_antisymm (le_trans hsingle hle) ((N [] q₀).nonneg a)
  simp only [P, evalProb, evalProbAt, sub_zero]
  have heq1 : (∑ a : Answer 2 .singleSet, (N [] q₀).prob a *
      (if Correct G X Y (outOf a) then (1 : ℝ) else 0)) =
      ∑ a : Answer 2 .singleSet, (N [] q₀).prob a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hwd : WithinDist .singleSet a (O q₀) δ
    · have hcor : Correct G X Y (outOf a) := by
        cases a with
        | none =>
          have hOn : O q₀ = none := by
            cases hO' : O q₀ with
            | none => rfl
            | some C => rw [hO'] at hwd; exact False.elim hwd
          have hnv : ¬ IsValidAdjSet G X Y ∅ := hO_iff.mp hOn
          exact Or.inr ⟨fun h => hnv (hvalid0.mp h), rfl⟩
        | some C =>
          have hOs : O q₀ ≠ none := by
            cases hO' : O q₀ with
            | none => rw [hO'] at hwd; exact False.elim hwd
            | some _ => simp
          have hv0 : IsValidAdjSet G X Y ∅ := not_not.mp (fun h => hOs (hO_iff.mpr h))
          exact Or.inl ⟨⟨∅, hv0⟩, ⟨∅, hv0, rfl⟩⟩
      rw [if_pos hcor, mul_one]
    · rw [hprob_zero a hwd, zero_mul]
  rw [heq1, (N [] q₀).sum_eq_one]

private def collapseN2 : Answer 2 .singleSet → Answer 2 .singleSet
  | none => none
  | some _ => some ∅

private def mapTreeN2 : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2) →
    DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2)
  | .halt out => .halt out
  | .ask q cont => .ask q (fun a => mapTreeN2 (cont (collapseN2 a)))

private def mkRawN2 : (h_col : List (Query 2 × Answer 2 .singleSet)) →
    (Fin h_col.length → Answer 2 .singleSet) → List (Query 2 × Answer 2 .singleSet)
  | [], _ => []
  | (q, _) :: rest, v =>
    (q, v ⟨0, Nat.succ_pos _⟩) :: mkRawN2 rest (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private def wRawN2 (N : NoiseKernel (Query 2) (Answer 2 .singleSet)) :
    (h_col : List (Query 2 × Answer 2 .singleSet)) →
    (Fin h_col.length → Answer 2 .singleSet) → ℝ
  | [], _ => 1
  | (q, b) :: rest, v =>
    if collapseN2 (v ⟨0, Nat.succ_pos _⟩) = b then
      (N (mkRawN2 rest (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) q).prob (v ⟨0, Nat.succ_pos _⟩) *
        wRawN2 N rest (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    else 0

/-- Exact collapse of Model (ii-prob) to Model (i) at `n = 2` under Interp. A (`singleSet`) for ALL `δ ≥ 0`. -/
theorem n2_singleSet_model2Prob_iff_model1 {X Y : Fin 2} (hXY : X ≠ Y)
    {δ ε η : ℝ} (hδ0 : 0 ≤ δ) {B : ℕ} :
    AchievableModel2Prob .singleSet 2 X Y δ ε η B ↔ AchievableModel1 .singleSet 2 X Y ε η B := by
  constructor
  · exact achievableModel1_of_model2Prob hδ0
  · rintro ⟨π, hπ⟩
    have hmap_use : ∀ {b} (T : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2)),
        T.UsesAtMost b → (mapTreeN2 T).UsesAtMost b := by
      intro b T
      induction T generalizing b with
      | halt out => intro _; cases b <;> dsimp [mapTreeN2, DetProtocol.UsesAtMost]
      | ask q cont ih =>
        intro hT
        cases b with
        | zero => exact False.elim hT
        | succ b' => exact fun a => ih (collapseN2 a) (hT (collapseN2 a))
    let π' : RandProtocol (Query 2) (Answer 2 .singleSet) (Output 2) B :=
      { numCoins := π.numCoins
        hCoins := π.hCoins
        weights := π.weights
        tree := fun i => mapTreeN2 (π.tree i)
        hBudget := fun i => hmap_use (π.tree i) (π.hBudget i) }
    refine ⟨π', ?_⟩
    intro m G hnoYX O hO N hN
    -- For any `G` at `n = 2`, `O q ∈ {none, some ∅}` for every `q`!
    have hO_collapse : ∀ q : Query 2, collapseN2 (O q) = O q := by
      intro q
      have hOq := hO q
      cases hval : O q with
      | none => rfl
      | some C =>
        rw [hval] at hOq
        have hall_XY : ∀ v : Fin 2, v = X ∨ v = Y := fun v => by omega
        have hdesc_all : ∀ v : Fin 2, v ∈ descXY G X Y := by
          intro v; rw [mem_descXY]; rcases hall_XY v with rfl | rfl
          · exact Or.inl Relation.ReflTransGen.refl
          · exact Or.inr Relation.ReflTransGen.refl
        have hC0 : C = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro v hvC
          exact Finset.disjoint_left.mp ((mem_minPrimarySets G X Y).mp hOq).1.1 hvC
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hdesc_all v))))
        subst hC0; rfl
    have hwRaw_nonneg : ∀ (h_col : List (Query 2 × Answer 2 .singleSet)) v, 0 ≤ wRawN2 N h_col v := by
      intro h_col
      induction h_col with
      | nil => intro _; norm_num [wRawN2]
      | cons hd rest ih =>
        rcases hd with ⟨q, b⟩
        intro v
        dsimp [wRawN2]
        split_ifs
        · exact mul_nonneg ((N _ q).nonneg _) (ih _)
        · exact le_rfl
    let Z : List (Query 2 × Answer 2 .singleSet) → ℝ := fun h_col => ∑ v, wRawN2 N h_col v
    have hZ_nonneg : ∀ h_col, 0 ≤ Z h_col := fun h_col => Finset.sum_nonneg (fun v _ => hwRaw_nonneg h_col v)
    let pushPMF : PMF_fin (Answer 2 .singleSet) → PMF_fin (Answer 2 .singleSet) := fun μ =>
      { prob := fun b => ∑ a : Answer 2 .singleSet, if collapseN2 a = b then μ.prob a else 0
        nonneg := fun b => Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact μ.nonneg a; exact le_rfl])
        sum_eq_one := by
          rw [Finset.sum_comm]
          calc ∑ a : Answer 2 .singleSet, ∑ b : Answer 2 .singleSet, (if collapseN2 a = b then μ.prob a else 0)
              = ∑ a : Answer 2 .singleSet, μ.prob a := by
                apply Finset.sum_congr rfl; intro a _; simp
            _ = 1 := μ.sum_eq_one }
    let N_avg : NoiseKernel (Query 2) (Answer 2 .singleSet) := fun h_col q =>
      if hZ : 0 < Z h_col then
        { prob := fun b => (Z h_col)⁻¹ * ∑ v, wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob b
          nonneg := fun b => by
            apply mul_nonneg (inv_nonneg.mpr (le_of_lt hZ))
            exact Finset.sum_nonneg (fun v _ => mul_nonneg (hwRaw_nonneg h_col v) ((pushPMF _).nonneg b))
          sum_eq_one := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hsum : (∑ v, ∑ b : Answer 2 .singleSet, wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob b) = Z h_col := by
              calc _ = ∑ v, wRawN2 N h_col v * ∑ b : Answer 2 .singleSet, (pushPMF (N (mkRawN2 h_col v) q)).prob b := by
                    apply Finset.sum_congr rfl; intro v _; rw [← Finset.mul_sum]
                _ = ∑ v, wRawN2 N h_col v * 1 := by
                    apply Finset.sum_congr rfl; intro v _; rw [(pushPMF _).sum_eq_one]
                _ = Z h_col := by simp [Z]
            rw [hsum, inv_mul_cancel₀ (ne_of_gt hZ)] }
      else PMF_fin.dirac (O q)
    -- Step 1: `N_avg` obeys Model (i) with parameter `ε`!
    have hNavg_m1 : ObeysModel1 O ε N_avg := by
      intro h_col q
      dsimp [N_avg]
      split_ifs with hZ
      · have hstep_v : ∀ v, 1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q) ≤ ε := by
          intro v
          rw [← (pushPMF (N (mkRawN2 h_col v) q)).sum_ne_eq_one_sub (O q)]
          have hle_raw : (∑ b : Answer 2 .singleSet, if b ≠ O q then (pushPMF (N (mkRawN2 h_col v) q)).prob b else 0) ≤
              ∑ a : Answer 2 .singleSet, if ¬ WithinDist .singleSet a (O q) δ then (N (mkRawN2 h_col v) q).prob a else 0 := by
            dsimp [pushPMF]
            have hrew : (∑ b : Answer 2 .singleSet,
                if b ≠ O q then ∑ a : Answer 2 .singleSet, if collapseN2 a = b then (N (mkRawN2 h_col v) q).prob a else 0 else 0) =
                ∑ a : Answer 2 .singleSet, if collapseN2 a ≠ O q then (N (mkRawN2 h_col v) q).prob a else 0 := by
              have h1 : ∀ b, (if b ≠ O q then ∑ a : Answer 2 .singleSet, if collapseN2 a = b then (N (mkRawN2 h_col v) q).prob a else 0 else 0) =
                  ∑ a : Answer 2 .singleSet, if b ≠ O q ∧ collapseN2 a = b then (N (mkRawN2 h_col v) q).prob a else 0 := by
                intro b; by_cases hb : b ≠ O q <;> simp [hb]
              simp_rw [h1]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              by_cases hc : collapseN2 a ≠ O q
              · rw [if_pos hc]
                rw [Finset.sum_eq_single (collapseN2 a)]
                · simp [hc]
                · intro b _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · push_neg at hc
                rw [if_neg (not_not.mpr hc)]
                apply Finset.sum_eq_zero; intro b _
                by_cases hcb : collapseN2 a = b
                · rw [← hcb, hc]; simp
                · simp [hcb]
            rw [hrew]
            apply Finset.sum_le_sum; intro a _
            by_cases hne : collapseN2 a ≠ O q
            · have hnw : ¬ WithinDist .singleSet a (O q) δ := by
                intro hwd
                apply hne
                cases ha : a <;> cases hO' : O q
                · rfl
                · rw [ha, hO'] at hwd; exact False.elim hwd
                · rw [ha, hO'] at hwd; exact False.elim hwd
                · have hc := hO_collapse q; rw [hO'] at hc; exact hc
              simp [hne, hnw]
            · simp only [hne, ite_false]; split_ifs <;> [exact le_rfl; exact (N _ q).nonneg a]
          exact le_trans hle_raw (hN (mkRawN2 h_col v) q)
        have hsum_le : ∑ v, wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q)) ≤ Z h_col * ε := by
          calc ∑ v, wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q))
              ≤ ∑ v, wRawN2 N h_col v * ε :=
                Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hstep_v v) (hwRaw_nonneg h_col v))
            _ = Z h_col * ε := by rw [← Finset.sum_mul]
        have hrew2 : 1 - (Z h_col)⁻¹ * ∑ v, wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob (O q) =
            (Z h_col)⁻¹ * ∑ v, wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q)) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          have hZne : Z h_col ≠ 0 := ne_of_gt hZ
          change _ = (Z h_col)⁻¹ * (Z h_col - _)
          rw [mul_sub, inv_mul_cancel₀ hZne]
        rw [hrew2]
        calc (Z h_col)⁻¹ * ∑ v, wRawN2 N h_col v * (1 - (pushPMF (N (mkRawN2 h_col v) q)).prob (O q))
            ≤ (Z h_col)⁻¹ * (Z h_col * ε) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hZ))
          _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hZ), one_mul]
      · simp only [PMF_fin.dirac, ite_true, sub_self]
        have h0le : (0 : ℝ) ≤ ∑ a : Answer 2 .singleSet,
            if ¬ WithinDist .singleSet a (O q) δ then (N [] q).prob a else 0 :=
          Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact le_rfl; exact (N [] q).nonneg a])
        exact le_trans h0le (hN [] q)
    -- Step 2: Exact identity `∑ v, wRawN2 N h_col v * evalProbAt (mkRawN2 h_col v) (mapTreeN2 T) N E = Z h_col * evalProbAt h_col T N_avg E`!
    have heq_tree : ∀ (T : DetProtocol (Query 2) (Answer 2 .singleSet) (Output 2))
        (h_col : List (Query 2 × Answer 2 .singleSet)),
        ∑ v, wRawN2 N h_col v * evalProbAt (mkRawN2 h_col v) (mapTreeN2 T) N (Correct G X Y) =
        Z h_col * evalProbAt h_col T N_avg (Correct G X Y) := by
      intro T
      induction T with
      | halt out =>
        intro h_col
        simp only [mapTreeN2, evalProbAt, Z]
        rw [← Finset.sum_mul]
      | ask q cont ih =>
        intro h_col
        dsimp only [mapTreeN2, evalProbAt]
        have hgroup : ∀ v,
            (∑ a : Answer 2 .singleSet, (N (mkRawN2 h_col v) q).prob a *
              evalProbAt ((q, a) :: mkRawN2 h_col v) (mapTreeN2 (cont (collapseN2 a))) N (Correct G X Y)) =
            ∑ b : Answer 2 .singleSet, ∑ a : Answer 2 .singleSet,
              if collapseN2 a = b then
                (N (mkRawN2 h_col v) q).prob a *
                  evalProbAt ((q, a) :: mkRawN2 h_col v) (mapTreeN2 (cont b)) N (Correct G X Y)
              else 0 := by
          intro v
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single (collapseN2 a)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hgroup, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep_b : ∀ b : Answer 2 .singleSet,
            (∑ v, ∑ a : Answer 2 .singleSet, wRawN2 N h_col v *
              (if collapseN2 a = b then
                (N (mkRawN2 h_col v) q).prob a *
                  evalProbAt ((q, a) :: mkRawN2 h_col v) (mapTreeN2 (cont b)) N (Correct G X Y)
              else 0)) =
            Z ((q, b) :: h_col) * evalProbAt ((q, b) :: h_col) (cont b) N_avg (Correct G X Y) := by
          intro b
          rw [← ih b ((q, b) :: h_col)]
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_nbij (fun v' => (fun i : Fin h_col.length => v' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, v' ⟨0, Nat.succ_pos _⟩)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ _ v₂ _ h
            simp only [Prod.mk.injEq] at h
            funext i
            rcases i with ⟨iv, hiv⟩
            cases iv with
            | zero => exact h.2
            | succ k => exact congrFun h.1 ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
          · intro p _
            refine ⟨Fin.cons p.2 p.1, Finset.mem_univ _, ?_⟩
            exact Prod.ext (funext fun _ => rfl) rfl
          · intro v' _
            dsimp [wRawN2, mkRawN2]
            split_ifs <;> ring
        simp_rw [hstep_b]
        have hZ_step : ∀ b : Answer 2 .singleSet,
            Z ((q, b) :: h_col) = Z h_col * (N_avg h_col q).prob b := by
          intro b
          have hZ_eq : Z ((q, b) :: h_col) =
              ∑ v, wRawN2 N h_col v * (pushPMF (N (mkRawN2 h_col v) q)).prob b := by
            dsimp [Z, pushPMF]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            refine Finset.sum_nbij (fun v' => (fun i : Fin h_col.length => v' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, v' ⟨0, Nat.succ_pos _⟩)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ _ v₂ _ h
              simp only [Prod.mk.injEq] at h
              funext i
              rcases i with ⟨iv, hiv⟩
              cases iv with
              | zero => exact h.2
              | succ k => exact congrFun h.1 ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
            · intro p _
              refine ⟨Fin.cons p.2 p.1, Finset.mem_univ _, ?_⟩
              exact Prod.ext (funext fun _ => rfl) rfl
            · intro v' _
              dsimp [wRawN2, mkRawN2]
              split_ifs <;> ring
          rw [hZ_eq]
          dsimp [N_avg]
          split_ifs with hZ
          · rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hZ), one_mul]
          · have hZ0 : Z h_col = 0 := le_antisymm (not_lt.mp hZ) (hZ_nonneg h_col)
            rw [hZ0, zero_mul]
            apply Finset.sum_eq_zero; intro v _
            have hv0 : wRawN2 N h_col v = 0 := by
              have hle : wRawN2 N h_col v ≤ Z h_col :=
                Finset.single_le_sum (fun u _ => hwRaw_nonneg h_col u) (Finset.mem_univ v)
              linarith [hwRaw_nonneg h_col v]
            rw [hv0, zero_mul]
        simp_rw [hZ_step, mul_assoc]
    have hrand_eq : evalRand π' N (Correct G X Y) = evalRand π N_avg (Correct G X Y) := by
      unfold evalRand
      apply Finset.sum_congr rfl; intro i _
      congr 1
      have h0 := heq_tree (π.tree i) []
      have hZ0 : Z [] = 1 := by
        dsimp [Z, wRawN2]
        simp
      have hsum0 : (∑ v : Fin 0 → Answer 2 .singleSet, wRawN2 N [] v *
          evalProbAt (mkRawN2 [] v) (mapTreeN2 (π.tree i)) N (Correct G X Y)) =
          evalProb (mapTreeN2 (π.tree i)) N (Correct G X Y) := by
        rw [Finset.sum_eq_single Fin.elim0]
        · simp [wRawN2, mkRawN2, evalProb]
        · intro v _ hv; exact absurd (Subsingleton.elim v Fin.elim0) hv
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [List.length_nil] at h0
      rw [hsum0, hZ0, one_mul] at h0
      exact h0
    rw [hrand_eq]
    exact hπ m G hnoYX O hO N_avg hNavg_m1

/-! ### Lemma L4.2: Parallel M-Bias Family (`n ≥ 4`, Even & Odd) & Theorem B1 (`ε ≥ 1/2`) -/

section ParallelMBias

variable {n : ℕ} (hn : 4 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)

def mbiasK (n : ℕ) : ℕ := (n - 2) / 2

noncomputable def mbiasA (i : Fin (mbiasK n)) : Fin n :=
  (otherEquiv hXY ⟨i.val, by unfold mbiasK; omega⟩).1

noncomputable def mbiasB (i : Fin (mbiasK n)) : Fin n :=
  (otherEquiv hXY ⟨mbiasK n + i.val, by unfold mbiasK; omega⟩).1

lemma mbiasA_ne_X (i : Fin (mbiasK n)) : mbiasA hXY i ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).1

lemma mbiasA_ne_Y (i : Fin (mbiasK n)) : mbiasA hXY i ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).2

lemma mbiasB_ne_X (i : Fin (mbiasK n)) : mbiasB hXY i ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).1

lemma mbiasB_ne_Y (i : Fin (mbiasK n)) : mbiasB hXY i ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).2

lemma mbiasA_inj : Function.Injective (mbiasA (n := n) hXY) := by
  intro i j h
  have := (otherEquiv hXY).injective (Subtype.ext h)
  exact Fin.ext (by simpa using congrArg Fin.val this)

lemma mbiasB_inj : Function.Injective (mbiasB (n := n) hXY) := by
  intro i j h
  have := (otherEquiv hXY).injective (Subtype.ext h)
  have hval : mbiasK n + i.val = mbiasK n + j.val := congrArg Fin.val this
  exact Fin.ext (by omega)

lemma mbiasA_ne_B (i j : Fin (mbiasK n)) : mbiasA hXY i ≠ mbiasB hXY j := by
  intro h
  have := (otherEquiv hXY).injective (Subtype.ext h)
  have hval : i.val = mbiasK n + j.val := congrArg Fin.val this
  omega

/-- Latent vertex indices for gadget `i`: `uX i`, `uM1 i`, `uM2 i` in `Fin (3 * mbiasK n)`. -/
def mbiasUX (i : Fin (mbiasK n)) : Fin (3 * mbiasK n) := ⟨i.val, by omega⟩
def mbiasUM1 (i : Fin (mbiasK n)) : Fin (3 * mbiasK n) := ⟨mbiasK n + i.val, by omega⟩
def mbiasUM2 (i : Fin (mbiasK n)) : Fin (3 * mbiasK n) := ⟨2 * mbiasK n + i.val, by omega⟩

/-- Parallel M-Bias DAG `G_b` for bitstring `b : Fin (mbiasK n) → Bool`. -/
noncomputable def mbiasDAG (b : Fin (mbiasK n) → Bool) : CausalDAG n (3 * mbiasK n) where
  edge a c :=
    match a, c with
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (∃ i, u = mbiasA hXY i ∧ v = Y) ∨
        (∃ i, b i = true ∧ u = mbiasB hXY i ∧ (v = mbiasA hXY i ∨ v = Y))
    | Sum.inr u, Sum.inl v =>
        (∃ i, u = mbiasUX i ∧ (v = X ∨ v = mbiasA hXY i)) ∨
        (∃ i, b i = false ∧ u = mbiasUM1 i ∧ (v = X ∨ v = mbiasB hXY i)) ∨
        (∃ i, b i = false ∧ u = mbiasUM2 i ∧ (v = Y ∨ v = mbiasB hXY i))
    | _, _ => False
  topo a :=
    match a with
    | Sum.inr _ => 0
    | Sum.inl v =>
        if ∃ i, v = mbiasB hXY i then 1
        else if ∃ i, v = mbiasA hXY i then 2
        else if v = X then 3
        else if v = Y then 4
        else 5
  acyclic := by
    intro a c hac
    cases a with
    | inr u =>
      cases c with
      | inr _ => exact False.elim hac
      | inl v =>
        dsimp only
        split_ifs <;> omega
    | inl u =>
      cases c with
      | inr _ => exact False.elim hac
      | inl v =>
        have hXnB : ¬ ∃ i, X = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_X hXY i h.symm
        have hXnA : ¬ ∃ i, X = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_X hXY i h.symm
        have hYnB : ¬ ∃ i, Y = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_Y hXY i h.symm
        have hYnA : ¬ ∃ i, Y = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_Y hXY i h.symm
        rcases hac with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, _, rfl, rfl | rfl⟩
        · simp [hXnB, hXnA, hYnB, hYnA, hXY.symm]
        · have hAnB : ¬ ∃ j, mbiasA hXY i = mbiasB hXY j := fun ⟨j, h⟩ => mbiasA_ne_B hXY i j h
          simp [hAnB, hYnB, hYnA, hXY.symm, show ∃ j, mbiasA hXY i = mbiasA hXY j from ⟨i, rfl⟩]
        · have hAnB : ¬ ∃ j, mbiasA hXY i = mbiasB hXY j := fun ⟨j, h⟩ => mbiasA_ne_B hXY i j h
          simp [hAnB, show ∃ j, mbiasB hXY i = mbiasB hXY j from ⟨i, rfl⟩,
            show ∃ j, mbiasA hXY i = mbiasA hXY j from ⟨i, rfl⟩]
        · simp [hYnB, hYnA, hXY.symm, show ∃ j, mbiasB hXY i = mbiasB hXY j from ⟨i, rfl⟩]

lemma mbiasDAG_no_Y_to_X (b : Fin (mbiasK n) → Bool) :
    ¬ Reaches (mbiasDAG hXY b).edge (Sum.inl Y) (Sum.inl X) := by
  intro h
  have hle := reaches_topo_le (mbiasDAG hXY b).acyclic h
  have hXnB : ¬ ∃ i, X = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_X hXY i h.symm
  have hXnA : ¬ ∃ i, X = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_X hXY i h.symm
  have hYnB : ¬ ∃ i, Y = mbiasB hXY i := fun ⟨i, h⟩ => mbiasB_ne_Y hXY i h.symm
  have hYnA : ¬ ∃ i, Y = mbiasA hXY i := fun ⟨i, h⟩ => mbiasA_ne_Y hXY i h.symm
  simp [mbiasDAG, hXnB, hXnA, hYnB, hYnA, hXY.symm] at hle

/-- Canonical valid adjustment set `S_b = {A_i} ∪ {B_i | b i = true}`. -/
noncomputable def mbiasTargetSet (b : Fin (mbiasK n) → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (∃ i, v = mbiasA hXY i) ∨ (∃ i, b i = true ∧ v = mbiasB hXY i))

lemma mbiasDAG_descXY (b : Fin (mbiasK n) → Bool) (v : Fin n) :
    v ∈ descXY (mbiasDAG hXY b) X Y ↔ v = X ∨ v = Y := by
  rw [mem_descXY]
  constructor
  · rintro (hXv | hYv)
    · rcases Relation.ReflTransGen.cases_head hXv with heq | ⟨w, hstep, hrest⟩
      · exact Or.inl (Sum.inl.inj heq).symm
      · cases w with
        | inr _ => exact False.elim hstep
        | inl wv =>
          have hwY : wv = Y := by
            rcases hstep with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
            · rfl
            · exact absurd h.symm (mbiasA_ne_X hXY i)
            · exact absurd h.symm (mbiasB_ne_X hXY i)
          subst hwY
          rcases Relation.ReflTransGen.cases_head hrest with heq2 | ⟨w2, hstep2, _⟩
          · exact Or.inr (Sum.inl.inj heq2).symm
          · cases w2 with
            | inr _ => exact False.elim hstep2
            | inl _ =>
              rcases hstep2 with ⟨hYX, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
              · exact absurd hYX.symm hXY
              · exact absurd h.symm (mbiasA_ne_Y hXY i)
              · exact absurd h.symm (mbiasB_ne_Y hXY i)
    · rcases Relation.ReflTransGen.cases_head hYv with heq | ⟨w, hstep, _⟩
      · exact Or.inr (Sum.inl.inj heq).symm
      · cases w with
        | inr _ => exact False.elim hstep
        | inl _ =>
          rcases hstep with ⟨hYX, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
          · exact absurd hYX.symm hXY
          · exact absurd h.symm (mbiasA_ne_Y hXY i)
          · exact absurd h.symm (mbiasB_ne_Y hXY i)
  · rintro (rfl | rfl)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr Relation.ReflTransGen.refl

/-- Every valid adjustment set of `mbiasDAG b` uniquely recovers `b` (`B_i ∈ S ↔ b i = true`),
and `mbiasTargetSet b` is valid! -/
lemma mbiasDAG_valid_recovers_bit (b : Fin (mbiasK n) → Bool) {S : Finset (Fin n)}
    (hS : IsValidAdjSet (mbiasDAG hXY b) X Y S) (i : Fin (mbiasK n)) :
    mbiasA hXY i ∈ S ∧ (mbiasB hXY i ∈ S ↔ b i = true) := by
  have hAi_in : mbiasA hXY i ∈ S := by
    by_contra hnot
    have he1 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl X) :=
      ⟨Or.inl ⟨i, rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have he2 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl (mbiasA hXY i)) :=
      ⟨Or.inl ⟨i, rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have he3 : pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inl Y) :=
      ⟨Or.inr (Or.inl ⟨i, rfl, rfl⟩), fun h => mbiasA_ne_X hXY i (Sum.inl.inj h.1)⟩
    let w : DAGWalk (pbdRel (mbiasDAG hXY b) X Y) (Sum.inl X) (Sum.inl Y) :=
      .cons (Or.inr he1) (.cons (Or.inl he2) (.cons (Or.inl he3) .nil))
    have hsimp : w.IsSimple := by
      simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY, mbiasA_ne_Y hXY i,
        (mbiasA_ne_X hXY i).symm]
    have hopen : IsAncOpen (pbdRel (mbiasDAG hXY b) X Y) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl X) (Sum.inr (mbiasUX i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inr (mbiasUX i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
      have hnc2 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl (mbiasA hXY i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl Y) (Sum.inl (mbiasA hXY i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he3 hc.2
      rw [if_neg hnc1, if_neg hnc2]
      exact ⟨inr_not_mem_obsSet, by simp [obsSet, hnot], trivial⟩
    exact hS.2.2.2 w hsimp hopen
  refine ⟨hAi_in, ?_⟩
  cases hb : b i with
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro hBi_in
    -- Open M-bias path `X ← uM1 i → B_i ← uM2 i → Y` with collider `B_i ∈ S`!
    have he1 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM1 i)) (Sum.inl X) :=
      ⟨Or.inr (Or.inl ⟨i, hb, rfl, Or.inl rfl⟩), fun h => by cases h.1⟩
    have he2 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM1 i)) (Sum.inl (mbiasB hXY i)) :=
      ⟨Or.inr (Or.inl ⟨i, hb, rfl, Or.inr rfl⟩), fun h => by cases h.1⟩
    have he3 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM2 i)) (Sum.inl (mbiasB hXY i)) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inr rfl⟩), fun h => by cases h.1⟩
    have he4 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUM2 i)) (Sum.inl Y) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inl rfl⟩), fun h => by cases h.1⟩
    let w : DAGWalk (pbdRel (mbiasDAG hXY b) X Y) (Sum.inl X) (Sum.inl Y) :=
      .cons (Or.inr he1) (.cons (Or.inl he2) (.cons (Or.inr he3) (.cons (Or.inl he4) .nil)))
    have hM12 : mbiasUM1 i ≠ mbiasUM2 i := by
      intro h; have := congrArg Fin.val h; simp [mbiasUM1, mbiasUM2] at this; omega
    have hsimp : w.IsSimple := by
      simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY, hM12, mbiasB_ne_Y hXY i,
        (mbiasB_ne_X hXY i).symm]
    have hopen : IsAncOpen (pbdRel (mbiasDAG hXY b) X Y) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl X) (Sum.inr (mbiasUM1 i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inr (mbiasUM1 i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
      have hnc3 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inr (mbiasUM2 i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl Y) (Sum.inr (mbiasUM2 i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he3 hc.1
      rw [if_neg hnc1, if_pos ⟨he2, he3⟩, if_neg hnc3]
      exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr hBi_in), inr_not_mem_obsSet, trivial⟩
    exact hS.2.2.2 w hsimp hopen
  | true =>
    simp only [iff_true]
    by_contra hBi_not
    -- Open path `X ← uX i → A_i ← B_i → Y` with collider `A_i ∈ S` and non-collider `B_i ∉ S`!
    have he1 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl X) :=
      ⟨Or.inl ⟨i, rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have he2 : pbdRel (mbiasDAG hXY b) X Y (Sum.inr (mbiasUX i)) (Sum.inl (mbiasA hXY i)) :=
      ⟨Or.inl ⟨i, rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have he3 : pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inl (mbiasA hXY i)) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inl rfl⟩), fun h => mbiasB_ne_X hXY i (Sum.inl.inj h.1)⟩
    have he4 : pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasB hXY i)) (Sum.inl Y) :=
      ⟨Or.inr (Or.inr ⟨i, hb, rfl, Or.inr rfl⟩), fun h => mbiasB_ne_X hXY i (Sum.inl.inj h.1)⟩
    let w : DAGWalk (pbdRel (mbiasDAG hXY b) X Y) (Sum.inl X) (Sum.inl Y) :=
      .cons (Or.inr he1) (.cons (Or.inl he2) (.cons (Or.inr he3) (.cons (Or.inl he4) .nil)))
    have hsimp : w.IsSimple := by
      simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY, mbiasA_ne_Y hXY i,
        mbiasB_ne_Y hXY i, (mbiasA_ne_X hXY i).symm, (mbiasB_ne_X hXY i).symm,
        mbiasA_ne_B hXY i i]
    have hopen : IsAncOpen (pbdRel (mbiasDAG hXY b) X Y) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl X) (Sum.inr (mbiasUX i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inr (mbiasUX i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
      have hnc3 : ¬ (pbdRel (mbiasDAG hXY b) X Y (Sum.inl (mbiasA hXY i)) (Sum.inl (mbiasB hXY i)) ∧
          pbdRel (mbiasDAG hXY b) X Y (Sum.inl Y) (Sum.inl (mbiasB hXY i))) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he3 hc.1
      rw [if_neg hnc1, if_pos ⟨he2, he3⟩, if_neg hnc3]
      exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr hAi_in), by simp [obsSet, hBi_not], trivial⟩
    exact hS.2.2.2 w hsimp hopen

lemma mbiasDAG_target_valid (b : Fin (mbiasK n) → Bool) :
    IsValidAdjSet (mbiasDAG hXY b) X Y (mbiasTargetSet hXY b) := by
  set S := mbiasTargetSet hXY b
  have hndesc : ∀ v ∈ S, v ∉ descXY (mbiasDAG hXY b) X Y := by
    intro v hv hdv
    rw [mbiasDAG_descXY] at hdv
    have hv' := (Finset.mem_filter.mp hv).2
    rcases hdv with rfl | rfl <;> rcases hv' with ⟨i, h⟩ | ⟨i, _, h⟩
    · exact mbiasA_ne_X hXY i h.symm
    · exact mbiasB_ne_X hXY i h.symm
    · exact mbiasA_ne_Y hXY i h.symm
    · exact mbiasB_ne_Y hXY i h.symm
  rw [district_criterion _ hXY (mbiasDAG_no_Y_to_X hXY b) hndesc]
  -- Show `Y` has NO incident district edge in `D(S)`!
  have hstep_B_false : ∀ {i : Fin (mbiasK n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
      b i = false → ¬ DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl (mbiasB hXY i)) (Sum.inl t) := by
    intro i t Obs hbi ⟨w, hlw, hfw, _, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ _ =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl _ =>
        rcases hfw.1 with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, hbj, h, _⟩
        · exact mbiasB_ne_X hXY i h
        · exact mbiasA_ne_B hXY j i h.symm
        · rw [mbiasB_inj hXY h] at hbi; rw [hbi] at hbj; cases hbj
  have hnoY : ∀ u : Fin n, ¬ DistrictEdge (mbiasDAG hXY b) X Y S u Y := by
    intro u hde
    rcases confoundingArc_exists_branch_peak (mbiasDAG hXY b) hde.2.2.1 hde.2.2.2 with
      ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
    -- Notice `Obs = obsSet (insert X (insert Y S))` contains `X, Y`, all `A_i`, and all `B_i` with `b i = true`!
    have hObs_eq : insert u (insert Y (((insert X (insert Y S)).erase u).erase Y)) = insert X (insert Y S) := by
      ext z
      have hYmem : Y ∈ insert X (insert Y S) := Finset.mem_insert_of_mem (Finset.mem_insert_self Y _)
      constructor
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hde.1
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hYmem
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      · intro hz
        by_cases hzu : z = u
        · subst hzu; exact Finset.mem_insert_self _ _
        · by_cases hzY : z = Y
          · subst hzY; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hzY, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩))
    rw [hObs_eq] at hc_av ha_path hb_path
    have hX_in : (Sum.inl X : Fin n ⊕ Fin (3 * mbiasK n)) ∈ obsSet (insert X (insert Y S)) :=
      mem_obsSet.mpr (Finset.mem_insert_self X _)
    have hAi_in : ∀ i, (Sum.inl (mbiasA hXY i) : Fin n ⊕ Fin (3 * mbiasK n)) ∈ obsSet (insert X (insert Y S)) := fun i =>
      mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨i, rfl⟩⟩)))
    -- Check all possible branching peaks `c`!
    cases c with
    | inl cv =>
      cases a₁ with
      | inr _ => exact False.elim hca
      | inl va =>
        -- Only `cv = mbiasB hXY i` with `b i = true` can have 2 distinct children — but then `cv ∈ S ⊆ Obs`!
        rcases hca with ⟨hcv, hva⟩ | ⟨i, hcv, hva⟩ | ⟨i, hbi, hcv, _⟩
        · subst cv; subst va
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            rcases hcb with ⟨_, hvb⟩ | ⟨j, h, _⟩ | ⟨j, _, h, _⟩
            · subst vb; exact hab₁ rfl
            · exact mbiasA_ne_X hXY j h.symm
            · exact mbiasB_ne_X hXY j h.symm
        · subst cv; subst va
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            rcases hcb with ⟨h, _⟩ | ⟨_, _, hvb⟩ | ⟨j, _, h, _⟩
            · exact mbiasA_ne_X hXY i h
            · subst vb; exact hab₁ rfl
            · exact mbiasA_ne_B hXY i j h
        · subst cv
          exact hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, hbi, rfl⟩⟩))))
    | inr lu =>
      -- `b₁` must reach `Y` avoiding `Obs` internally, so `b₁ = inl Y` OR `b₁ ∉ Obs` and reaches `Y`.
      cases b₁ with
      | inr _ => exact False.elim hcb
      | inl vb =>
        rcases hcb with ⟨i, hlu, hvb | hvb⟩ | ⟨i, hbi, hlu, hvb | hvb⟩ | ⟨i, hbi, hlu, hvb | hvb⟩
        · -- `vb = X`: `X ≠ Y` and `X ∈ Obs`, so `hb_path` fails!
          subst vb
          rcases hb_path with hXY' | hdp
          · exact hXY (Sum.inl.inj hXY')
          · exact hdp.choose_spec.2.2.1 hX_in
        · -- `vb = A_i`: `A_i ≠ Y` and `A_i ∈ Obs`, so `hb_path` fails!
          subst vb
          rcases hb_path with hAY | hdp
          · exact mbiasA_ne_Y hXY i (Sum.inl.inj hAY)
          · exact hdp.choose_spec.2.2.1 (hAi_in i)
        · -- `lu = uM1 i, vb = X`: `X ∈ Obs`, fails!
          subst vb
          rcases hb_path with hXY' | hdp
          · exact hXY (Sum.inl.inj hXY')
          · exact hdp.choose_spec.2.2.1 hX_in
        · -- `lu = uM1 i, b i = false, vb = B_i`: `B_i` has NO outgoing edges when `b i = false`!
          subst vb
          rcases hb_path with hBY | hdp
          · exact mbiasB_ne_Y hXY i (Sum.inl.inj hBY)
          · exact hstep_B_false hbi hdp
        · -- `lu = uM2 i, b i = false, vb = Y`: then `a₁` must be `B_i`, which has NO outgoing edges and `B_i ∉ Obs`!
          subst lu; subst vb
          have ha_Bi : a₁ = Sum.inl (mbiasB hXY i) := by
            cases a₁ with
            | inr _ => exact False.elim hca
            | inl va =>
              rcases hca with ⟨j, hu_eq, _⟩ | ⟨j, _, hu_eq, _⟩ | ⟨j, _, hu_eq, hva | hva⟩
              · have := congrArg Fin.val hu_eq; simp [mbiasUX, mbiasUM2] at this; omega
              · have := congrArg Fin.val hu_eq; simp [mbiasUM1, mbiasUM2] at this; omega
              · subst va; exact absurd rfl hab₁
              · have hij : i = j := Fin.ext (by have := congrArg Fin.val hu_eq; simp [mbiasUM2] at this; omega)
                subst hij; rw [hva]
          rw [ha_Bi] at ha_path
          rcases ha_path with huB | hdp
          · have hu_eq : mbiasB hXY i = u := Sum.inl.inj huB
            have hBmem : mbiasB hXY i ∈ insert X (insert Y S) := hu_eq ▸ hde.1
            simp only [Finset.mem_insert] at hBmem
            rcases hBmem with hBX | hBY | hBS
            · exact mbiasB_ne_X hXY i hBX
            · exact mbiasB_ne_Y hXY i hBY
            · rcases (Finset.mem_filter.mp hBS).2 with ⟨j, hBA⟩ | ⟨j, hbj, hBB⟩
              · exact mbiasA_ne_B hXY j i hBA.symm
              · rw [mbiasB_inj hXY hBB] at hbi; rw [hbi] at hbj; cases hbj
          · exact hstep_B_false hbi hdp
        · -- `lu = uM2 i, b i = false, vb = B_i`: `B_i` has no outgoing edges!
          subst vb
          rcases hb_path with hBY | hdp
          · exact mbiasB_ne_Y hXY i (Sum.inl.inj hBY)
          · exact hstep_B_false hbi hdp
  intro hreach
  rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, hde⟩
  · exact hXY heq.symm
  · exact hnoY u hde

/-- Lemma L4.2(3): For every query `q` on `mbiasDAG b`, `|L*(q)| ≤ 1` and `b ↦ L*(q)` depends
on at most ONE coordinate `b i`, taking at most 2 distinct values across all `2^k` bitstrings. -/
lemma mbiasDAG_oracle_le_two (q : Query n) :
    (∀ b : Fin (mbiasK n) → Bool, (MinPrimarySets (mbiasDAG hXY b) X Y q).card ≤ 1) ∧
    ∃ (L₀ L₁ : Finset (Finset (Fin n))),
      ∀ b : Fin (mbiasK n) → Bool,
        MinPrimarySets (mbiasDAG hXY b) X Y q = L₀ ∨
        MinPrimarySets (mbiasDAG hXY b) X Y q = L₁ := by
  -- Helper: characterize `HasConfoundingArc (mbiasDAG hXY b) P Q T` for ANY `P ≠ Q` and `T`!
  -- Notice every branching peak `c` belongs to gadget `i` (`uX i`, `uM1 i`, `uM2 i`, or `B_i`).
  -- Specifically, `HasConfoundingArc (mbiasDAG hXY b) P Q T` holds iff `∃ i, GadgetArc b i P Q T`
  -- where:
  --   - `{P, Q} = {X, Y}`: `∃ i, mbiasA i ∉ T` (independent of `b`!)
  --   - `{P, Q} = {X, A_i}`: `True` (via `uX i`, independent of `b`!)
  --   - `{P, Q} = {A_i, Y}`: `X ∉ T ∨ (b i = true ∧ mbiasB i ∉ T)` (depends ONLY on `b i`!)
  --   - `{P, Q} = {X, B_i}` or `{Y, B_i}`: `b i = false` (depends ONLY on `b i`!)
  --   - all other pairs: `False`!
  have harc_char : ∀ (b : Fin (mbiasK n) → Bool) {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      HasConfoundingArc (mbiasDAG hXY b) P Q T ↔
        (((P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X)) ∧ ∃ i, mbiasA hXY i ∉ T) ∨
        (∃ i, (P = X ∧ Q = mbiasA hXY i) ∨ (P = mbiasA hXY i ∧ Q = X)) ∨
        (∃ i, ((P = mbiasA hXY i ∧ Q = Y) ∨ (P = Y ∧ Q = mbiasA hXY i)) ∧
          (X ∉ T ∨ (b i = true ∧ mbiasB hXY i ∉ T))) ∨
        (∃ i, b i = false ∧ ((P = X ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = X) ∨
          (P = Y ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = Y))) := by
    intro b P Q hPQ T
    -- Helper: what vertices can be reached by a non-empty forward path in `mbiasDAG b`?
    have hstep_X : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl X) (Sum.inl t) →
        t = Y ∧ Sum.inl X ∉ Obs := by
      intro t Obs ⟨w, hlw, hfw, hXav, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl m₁ =>
          have hmY : m₁ = Y := by
            rcases hfw.1 with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
            · rfl
            · exact absurd h.symm (mbiasA_ne_X hXY i)
            · exact absurd h.symm (mbiasB_ne_X hXY i)
          subst hmY
          cases rest with
          | nil => exact ⟨rfl, hXav⟩
          | @cons _ m₂ _ _ _ =>
            cases m₂ with
            | inr _ => exact False.elim hfw.2.1
            | inl _ =>
              rcases hfw.2.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
              · exact absurd h.symm hXY
              · exact absurd h.symm (mbiasA_ne_Y hXY i)
              · exact absurd h.symm (mbiasB_ne_Y hXY i)
    have hstep_Y : ∀ {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        ¬ DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl Y) (Sum.inl t) := by
      intro t Obs ⟨w, hlw, hfw, _, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ _ =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl _ =>
          rcases hfw.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨i, _, h, _⟩
          · exact hXY h.symm
          · exact mbiasA_ne_Y hXY i h.symm
          · exact mbiasB_ne_Y hXY i h.symm
    have hstep_A : ∀ {i : Fin (mbiasK n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl (mbiasA hXY i)) (Sum.inl t) →
        t = Y ∧ Sum.inl (mbiasA hXY i) ∉ Obs := by
      intro i t Obs ⟨w, hlw, hfw, hAav, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl m₁ =>
          have hmY : m₁ = Y := by
            rcases hfw.1 with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, _, h, _⟩
            · exact absurd h (mbiasA_ne_X hXY i)
            · rfl
            · exact absurd h (mbiasA_ne_B hXY i j)
          subst hmY
          cases rest with
          | nil => exact ⟨rfl, hAav⟩
          | @cons _ m₂ _ _ _ =>
            cases m₂ with
            | inr _ => exact False.elim hfw.2.1
            | inl _ =>
              rcases hfw.2.1 with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, _, h, _⟩
              · exact absurd h.symm hXY
              · exact absurd h.symm (mbiasA_ne_Y hXY j)
              · exact absurd h.symm (mbiasB_ne_Y hXY j)
    have hstep_B_false : ∀ {i : Fin (mbiasK n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (3 * mbiasK n))},
        b i = false → ¬ DirPathAvoid (mbiasDAG hXY b).edge Obs (Sum.inl (mbiasB hXY i)) (Sum.inl t) := by
      intro i t Obs hbi ⟨w, hlw, hfw, _, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ _ =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl _ =>
          rcases hfw.1 with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, hbj, h, _⟩
          · exact mbiasB_ne_X hXY i h
          · exact mbiasA_ne_B hXY j i h.symm
          · rw [mbiasB_inj hXY h] at hbi; rw [hbi] at hbj; cases hbj
    constructor
    · intro harc
      rcases confoundingArc_exists_branch_peak (mbiasDAG hXY b) hPQ harc with
        ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
      cases c with
      | inl cv =>
        cases a₁ with
        | inr _ => exact False.elim hca
        | inl va =>
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            -- Only `cv = mbiasB hXY i` with `b i = true` can have two distinct children `mbiasA i` and `Y`!
            have hcvB : ∃ i, b i = true ∧ cv = mbiasB hXY i ∧
                ((va = mbiasA hXY i ∧ vb = Y) ∨ (va = Y ∧ vb = mbiasA hXY i)) := by
              rcases hca with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hbi, rfl, rfl | rfl⟩
              · rcases hcb with ⟨_, rfl⟩ | ⟨j, h, _⟩ | ⟨j, _, h, _⟩
                · exact absurd rfl hab₁
                · exact absurd h.symm (mbiasA_ne_X hXY j)
                · exact absurd h.symm (mbiasB_ne_X hXY j)
              · rcases hcb with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, _, h, _⟩
                · exact absurd h (mbiasA_ne_X hXY i)
                · exact absurd rfl hab₁
                · exact absurd h (mbiasA_ne_B hXY i j)
              · rcases hcb with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, _, h, rfl | rfl⟩
                · exact absurd h (mbiasB_ne_X hXY i)
                · exact absurd h (mbiasA_ne_B hXY j i).symm
                · rw [mbiasB_inj hXY h] at hab₁; exact absurd rfl hab₁
                · exact ⟨i, hbi, rfl, Or.inl ⟨rfl, rfl⟩⟩
              · rcases hcb with ⟨h, _⟩ | ⟨j, h, _⟩ | ⟨j, _, h, rfl | rfl⟩
                · exact absurd h (mbiasB_ne_X hXY i)
                · exact absurd h (mbiasA_ne_B hXY j i).symm
                · have hij := mbiasB_inj hXY h; subst hij; exact ⟨i, hbi, rfl, Or.inr ⟨rfl, rfl⟩⟩
                · exact absurd rfl hab₁
            rcases hcvB with ⟨i, hbi, hcv, ⟨hva, hvb⟩ | ⟨hva, hvb⟩⟩
            · subst cv; subst va; subst vb
              have hBiT : mbiasB hXY i ∉ T := fun h =>
                hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
              have hQY : Q = Y := by
                rcases hb_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              subst Q
              have hPA : P = mbiasA hXY i := by
                rcases ha_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd (hstep_A hdp).1 hPQ
              subst P
              exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hbi, hBiT⟩⟩))
            · subst cv; subst va; subst vb
              have hBiT : mbiasB hXY i ∉ T := fun h =>
                hc_av (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
              have hPY : P = Y := by
                rcases ha_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              subst P
              have hQA : Q = mbiasA hXY i := by
                rcases hb_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd (hstep_A hdp).1 hPQ.symm
              subst Q
              exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨hbi, hBiT⟩⟩))
      | inr lu =>
        cases a₁ with
        | inr _ => exact False.elim hca
        | inl va =>
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            rcases hca with ⟨i, hlu, hva | hva⟩ | ⟨i, hbi, hlu, hva | hva⟩ | ⟨i, hbi, hlu, hva | hva⟩
            · -- `lu = uX i`, `va = X`, so `vb = A_i`!
              subst lu; subst va
              have hvb : vb = mbiasA hXY i := by
                rcases hcb with ⟨j, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, _⟩
                · subst vb; exact absurd rfl hab₁
                · have hij : i = j := Fin.ext (by simpa [mbiasUX] using congrArg Fin.val heq)
                  subst hij; exact h2
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
              subst vb
              rcases ha_path with hPX | hXdp <;> rcases hb_path with hQA | hAdp
              · exact Or.inr (Or.inl ⟨i, Or.inl ⟨(Sum.inl.inj hPX).symm, (Sum.inl.inj hQA).symm⟩⟩)
              · rcases hstep_A hAdp with ⟨hQY, hAav⟩
                have hPX' := (Sum.inl.inj hPX).symm; subst P; subst Q
                exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, i, fun h => hAav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))⟩
              · rcases hstep_X hXdp with ⟨hPY, hXav⟩
                have hQA' := (Sum.inl.inj hQA).symm; subst P; subst Q
                exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩, Or.inl (fun h => hXav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))⟩))
              · exact absurd ((hstep_X hXdp).1.trans (hstep_A hAdp).1.symm) hPQ
            · -- `lu = uX i`, `va = A_i`, so `vb = X`!
              subst lu; subst va
              have hvb : vb = X := by
                rcases hcb with ⟨j, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, _⟩
                · exact h1
                · have hij : i = j := Fin.ext (by simpa [mbiasUX] using congrArg Fin.val heq)
                  subst hij; subst vb; exact absurd rfl hab₁
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
              subst vb
              rcases ha_path with hPA | hAdp <;> rcases hb_path with hQX | hXdp
              · exact Or.inr (Or.inl ⟨i, Or.inr ⟨(Sum.inl.inj hPA).symm, (Sum.inl.inj hQX).symm⟩⟩)
              · rcases hstep_X hXdp with ⟨hQY, hXav⟩
                have hPA' := (Sum.inl.inj hPA).symm; subst P; subst Q
                exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩, Or.inl (fun h => hXav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))⟩))
              · rcases hstep_A hAdp with ⟨hPY, hAav⟩
                have hQX' := (Sum.inl.inj hQX).symm; subst P; subst Q
                exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, i, fun h => hAav (mem_obsSet.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))⟩
              · exact absurd ((hstep_A hAdp).1.trans (hstep_X hXdp).1.symm) hPQ
            · -- `lu = uM1 i`, `b i = false`, `va = X`, `vb = B_i`!
              subst lu; subst va
              have hvb : vb = mbiasB hXY i := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · subst vb; exact absurd rfl hab₁
                · have hij : i = j := Fin.ext (by have := congrArg Fin.val heq; simp [mbiasUM1] at this; omega)
                  subst hij; exact h2
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
              subst vb
              have hQB : Q = mbiasB hXY i := by
                rcases hb_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              subst Q
              rcases ha_path with hPX | hXdp
              · exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inl ⟨(Sum.inl.inj hPX).symm, rfl⟩⟩))
              · rcases hstep_X hXdp with ⟨hPY, _⟩; subst P
                exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
            · -- `lu = uM1 i`, `b i = false`, `va = B_i`, `vb = X`!
              subst lu; subst va
              have hvb : vb = X := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩ | ⟨j, _, heq, _⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM1] at this; omega
                · exact h1
                · have hij : i = j := Fin.ext (by have := congrArg Fin.val heq; simp [mbiasUM1] at this; omega)
                  subst hij; subst vb; exact absurd rfl hab₁
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
              subst vb
              have hPB : P = mbiasB hXY i := by
                rcases ha_path with h | hdp
                · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              subst P
              rcases hb_path with hQX | hXdp
              · exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inl ⟨rfl, (Sum.inl.inj hQX).symm⟩)⟩))
              · rcases hstep_X hXdp with ⟨hQY, _⟩; subst Q
                exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
            · -- `lu = uM2 i`, `b i = false`, `va = Y`, `vb = B_i`!
              subst lu; subst va
              have hvb : vb = mbiasB hXY i := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
                · subst vb; exact absurd rfl hab₁
                · have hij : i = j := Fin.ext (by have := congrArg Fin.val heq; simp [mbiasUM2] at this; omega)
                  subst hij; exact h2
              subst vb
              have hPY : P = Y := by
                rcases ha_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              have hQB : Q = mbiasB hXY i := by
                rcases hb_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inl ⟨hPY, hQB⟩))⟩))
            · -- `lu = uM2 i`, `b i = false`, `va = B_i`, `vb = Y`!
              subst lu; subst va
              have hvb : vb = Y := by
                rcases hcb with ⟨j, heq, _⟩ | ⟨j, _, heq, _⟩ | ⟨j, _, heq, h1 | h2⟩
                · have := congrArg Fin.val heq; simp [mbiasUX, mbiasUM2] at this; omega
                · have := congrArg Fin.val heq; simp [mbiasUM1, mbiasUM2] at this; omega
                · exact h1
                · have hij : i = j := Fin.ext (by have := congrArg Fin.val heq; simp [mbiasUM2] at this; omega)
                  subst hij; subst vb; exact absurd rfl hab₁
              subst vb
              have hPB : P = mbiasB hXY i := by
                rcases ha_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp (hstep_B_false hbi)
              have hQY : Q = Y := by
                rcases hb_path with h | hdp; · exact (Sum.inl.inj h).symm
                · exact absurd hdp hstep_Y
              exact Or.inr (Or.inr (Or.inr ⟨i, hbi, Or.inr (Or.inr (Or.inr ⟨hPB, hQY⟩))⟩))
    · -- `(⇐)`: construct explicit 1-step or 2-step confounding arcs!
      have hmk1 : ∀ {u : Fin (3 * mbiasK n)} {U V : Fin n},
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl U) →
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl V) →
          HasConfoundingArc (mbiasDAG hXY b) U V T := fun {u} _ _ h1 h2 =>
        ⟨Sum.inr u,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
      have hmk2 : ∀ {u : Fin (3 * mbiasK n)} {U M V : Fin n},
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl U) →
          (mbiasDAG hXY b).edge (Sum.inr u) (Sum.inl M) →
          (mbiasDAG hXY b).edge (Sum.inl M) (Sum.inl V) →
          (Sum.inl M : Fin n ⊕ Fin (3 * mbiasK n)) ∉ obsSet (insert U (insert V T)) →
          HasConfoundingArc (mbiasDAG hXY b) U V T := fun {u} _ _ _ h1 h2 h3 hMav =>
        ⟨Sum.inr u,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) (.cons (Or.inl h3) .nil), Nat.succ_pos _, ⟨h2, h3, trivial⟩,
            inr_not_mem_obsSet, ⟨hMav, trivial⟩⟩⟩
      have hmkObs1 : ∀ {C U V : Fin n},
          (mbiasDAG hXY b).edge (Sum.inl C) (Sum.inl U) →
          (mbiasDAG hXY b).edge (Sum.inl C) (Sum.inl V) →
          (Sum.inl C : Fin n ⊕ Fin (3 * mbiasK n)) ∉ obsSet (insert U (insert V T)) →
          HasConfoundingArc (mbiasDAG hXY b) U V T := fun {C} _ _ h1 h2 hCav =>
        ⟨Sum.inl C,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, hCav, trivial⟩,
          ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, hCav, trivial⟩⟩
      rintro (⟨⟨hP, hQ⟩ | ⟨hP, hQ⟩, i, hiT⟩ | ⟨i, ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩ |
          ⟨i, ⟨hP, hQ⟩ | ⟨hP, hQ⟩, hXT | ⟨hbi, hBiT⟩⟩ |
          ⟨i, hbi, ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩⟩)
      · subst P; subst Q
        exact hmk2 (u := mbiasUX i) (M := mbiasA hXY i)
          (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
          (by simp [obsSet, mbiasA_ne_X hXY i, mbiasA_ne_Y hXY i, hiT])
      · subst P; subst Q; rw [hasConfoundingArc_symm]
        exact hmk2 (u := mbiasUX i) (M := mbiasA hXY i)
          (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
          (by simp [obsSet, mbiasA_ne_X hXY i, mbiasA_ne_Y hXY i, hiT])
      · subst P; subst Q
        exact hmk1 (u := mbiasUX i) (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨i, rfl, Or.inr rfl⟩)
      · subst P; subst Q
        exact hmk1 (u := mbiasUX i) (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inl ⟨i, rfl, Or.inl rfl⟩)
      · subst P; subst Q
        exact hmk2 (u := mbiasUX i) (M := X)
          (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          (by simp [obsSet, (mbiasA_ne_X hXY i).symm, hXY, hXT])
      · subst P; subst Q
        exact hmkObs1 (C := mbiasB hXY i)
          (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩))
          (by simp [obsSet, (mbiasA_ne_B hXY i i).symm, mbiasB_ne_Y hXY i, hBiT])
      · subst P; subst Q; rw [hasConfoundingArc_symm]
        exact hmk2 (u := mbiasUX i) (M := X)
          (Or.inl ⟨i, rfl, Or.inr rfl⟩) (Or.inl ⟨i, rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, rfl⟩)
          (by simp [obsSet, (mbiasA_ne_X hXY i).symm, hXY, hXT])
      · subst P; subst Q; rw [hasConfoundingArc_symm]
        exact hmkObs1 (C := mbiasB hXY i)
          (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩))
          (by simp [obsSet, (mbiasA_ne_B hXY i i).symm, mbiasB_ne_Y hXY i, hBiT])
      · subst P; subst Q
        exact hmk1 (u := mbiasUM1 i) (Or.inr (Or.inl ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inl ⟨i, hbi, rfl, Or.inr rfl⟩))
      · subst P; subst Q
        exact hmk1 (u := mbiasUM1 i) (Or.inr (Or.inl ⟨i, hbi, rfl, Or.inr rfl⟩)) (Or.inr (Or.inl ⟨i, hbi, rfl, Or.inl rfl⟩))
      · subst P; subst Q
        exact hmk1 (u := mbiasUM2 i) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩))
      · subst P; subst Q
        exact hmk1 (u := mbiasUM2 i) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inr rfl⟩)) (Or.inr (Or.inr ⟨i, hbi, rfl, Or.inl rfl⟩))
  -- Now read off `MinPrimarySets` directly from `harc_char`!
  -- Notice `descXY (mbiasDAG hXY b) X Y = {X, Y}` is independent of `b`!
  have hdesc_eq : ∀ b, descXY (mbiasDAG hXY b) X Y = {X, Y} := by
    intro b; ext v; simp [mbiasDAG_descXY]
  set P := q.pair.fst
  set Q := q.pair.snd
  have hPQ : P ≠ Q := ne_of_lt q.pair.hlt
  -- Helper: if `∀ b, L(b) = L(b_const)` when `b i` agrees, then `L` takes at most 2 values!
  -- Even cleaner: directly compute the exact `MinPrimarySets` in each case (always `∅` or `{S_uniq}`)!
  have hsingle_or_empty : ∀ (b : Fin (mbiasK n) → Bool) (R : Finset (Fin n)),
      (∀ C, IsAdmissibleBlocker (mbiasDAG hXY b) X Y q C ↔
        Disjoint C (insert P (insert Q (q.cond ∪ {X, Y}))) ∧ R ⊆ C) →
      (Disjoint R (insert P (insert Q (q.cond ∪ {X, Y}))) →
        MinPrimarySets (mbiasDAG hXY b) X Y q = {R}) := by
    intro b R hiff hRdisj
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    have hRadm : IsAdmissibleBlocker (mbiasDAG hXY b) X Y q R := (hiff R).mpr ⟨hRdisj, Finset.Subset.refl R⟩
    constructor
    · rintro ⟨hC, hmin⟩
      have hRC := ((hiff C).mp hC).2
      by_contra hne
      exact hmin R (Finset.ssubset_iff_subset_ne.mpr ⟨hRC, Ne.symm hne⟩) hRadm
    · rintro rfl
      refine ⟨hRadm, fun C' hss hC' => hss.2 ((hiff C').mp hC').2⟩
  -- Split on the pair `(P, Q)`!
  by_cases hXY_pair : (P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X)
  · set allA : Finset (Fin n) := (Finset.univ.image (mbiasA hXY)) \ q.cond
    have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = {allA} := by
      intro b
      apply hsingle_or_empty b allA
      · intro C
        unfold IsAdmissibleBlocker
        rw [hdesc_eq b, harc_char b hPQ]
        constructor
        · rintro ⟨hdisj, hno⟩
          refine ⟨hdisj, fun v hv => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_image] at hv
          rcases hv.1 with ⟨i, _, rfl⟩
          by_contra hvC
          exact hno (Or.inl ⟨hXY_pair, i, by simp [hv.2, hvC]⟩)
        · rintro ⟨hdisj, hsub⟩
          refine ⟨hdisj, ?_⟩
          rintro (⟨_, i, hi⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ | ⟨i, _, h4⟩)
          · by_cases hT : mbiasA hXY i ∈ q.cond
            · exact hi (Finset.mem_union_left _ hT)
            · exact hi (Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hT⟩)))
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_Y hXY i (h2.symm.trans hQ)
            · exact hXY (h1.symm.trans hP)
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasA_ne_Y hXY i (h1.symm.trans hP)
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasA_ne_Y hXY i (h1.symm.trans hP)
          · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasA_ne_Y hXY i (h2.symm.trans hQ)
            · exact mbiasA_ne_X hXY i (h2.symm.trans hQ)
          · rcases h4 with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;>
            rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
            · exact mbiasB_ne_Y hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasB_ne_Y hXY i (h1.symm.trans hP)
            · exact mbiasB_ne_Y hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h2.symm.trans hQ)
            · exact mbiasB_ne_X hXY i (h1.symm.trans hP)
            · exact mbiasB_ne_Y hXY i (h1.symm.trans hP)
      · rw [Finset.disjoint_left]
        intro v hv hbad
        rw [Finset.mem_sdiff, Finset.mem_image] at hv
        rcases hv.1 with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hbad
        rcases hbad with h1 | h2 | hT | hX | hY
        · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
          · exact mbiasA_ne_X hXY i (h1.trans hP)
          · exact mbiasA_ne_Y hXY i (h1.trans hP)
        · rcases hXY_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
          · exact mbiasA_ne_Y hXY i (h2.trans hQ)
          · exact mbiasA_ne_X hXY i (h2.trans hQ)
        · exact hv.2 hT
        · exact mbiasA_ne_X hXY i hX
        · exact mbiasA_ne_Y hXY i hY
    exact ⟨fun b => by rw [hL_eq b, Finset.card_singleton], {allA}, {allA}, fun b => Or.inl (hL_eq b)⟩
  · by_cases hXA : ∃ i, (P = X ∧ Q = mbiasA hXY i) ∨ (P = mbiasA hXY i ∧ Q = X)
    · have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = ∅ := by
        intro b
        apply Finset.eq_empty_of_forall_notMem
        intro C hC
        apply ((mem_minPrimarySets _ X Y).mp hC).1.2
        rw [harc_char b hPQ]
        exact Or.inr (Or.inl hXA)
      exact ⟨fun b => by rw [hL_eq b, Finset.card_empty]; omega, ∅, ∅, fun b => Or.inl (hL_eq b)⟩
    · by_cases hAY : ∃ i, (P = mbiasA hXY i ∧ Q = Y) ∨ (P = Y ∧ Q = mbiasA hXY i)
      · rcases hAY with ⟨i, hAYi⟩
        -- Depends ONLY on `b i`!
        by_cases hXT : X ∈ q.cond
        · -- `X ∈ T`, so `uX i` is blocked; if `b i = false` or `B_i ∈ T` → `{∅}`; if `b i = true` and `B_i ∉ T` → `{{B_i}}`
          have hL_false : ∀ b : Fin (mbiasK n) → Bool, (b i = false ∨ mbiasB hXY i ∈ q.cond) →
              MinPrimarySets (mbiasDAG hXY b) X Y q = {∅} := by
            intro b hcase
            apply hsingle_or_empty b ∅ _ (Finset.disjoint_empty_left _)
            intro C
            unfold IsAdmissibleBlocker
            rw [hdesc_eq b, harc_char b hPQ]
            constructor
            · intro ⟨hdisj, _⟩; exact ⟨hdisj, Finset.empty_subset _⟩
            · intro ⟨hdisj, _⟩
              refine ⟨hdisj, ?_⟩
              rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, hjAY, hXnot | ⟨hbj, hBjnot⟩⟩ | ⟨j, _, h4⟩)
              · exact hXY_pair h1
              · exact hXA ⟨j, h2⟩
              · exact hXnot (Finset.mem_union_left _ hXT)
              · have hij : j = i := by
                  rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;> rcases hjAY with ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩
                  · exact mbiasA_inj hXY (hP'.symm.trans hP)
                  · exact absurd (hP'.symm.trans hP) (mbiasA_ne_Y hXY i).symm
                  · exact absurd (hQ'.symm.trans hQ) (mbiasA_ne_Y hXY i).symm
                  · exact mbiasA_inj hXY (hQ'.symm.trans hQ)
                subst hij
                rcases hcase with hbf | hBT
                · rw [hbf] at hbj; cases hbj
                · exact hBjnot (Finset.mem_union_left _ hBT)
              · rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
                rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact mbiasA_ne_X hXY i (hP.symm.trans h1)
                · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                · exact mbiasA_ne_Y hXY i (hP.symm.trans h1)
                · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                · exact hXY (h1.symm.trans hP)
                · exact mbiasA_ne_X hXY i (hQ.symm.trans h2)
                · exact mbiasA_ne_B hXY i j (hQ.symm.trans h2)
                · exact mbiasB_ne_Y hXY j (h1.symm.trans hP)
          have hL_true : ∀ b : Fin (mbiasK n) → Bool, b i = true → mbiasB hXY i ∉ q.cond →
              MinPrimarySets (mbiasDAG hXY b) X Y q = {{mbiasB hXY i}} := by
            intro b hbt hBnT
            apply hsingle_or_empty b {mbiasB hXY i}
            · intro C
              unfold IsAdmissibleBlocker
              rw [hdesc_eq b, harc_char b hPQ]
              constructor
              · rintro ⟨hdisj, hno⟩
                refine ⟨hdisj, Finset.singleton_subset_iff.mpr ?_⟩
                by_contra hBnC
                exact hno (Or.inr (Or.inr (Or.inl ⟨i, hAYi, Or.inr ⟨hbt, by simp [hBnT, hBnC]⟩⟩)))
              · rintro ⟨hdisj, hsub⟩
                refine ⟨hdisj, ?_⟩
                rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, hjAY, hXnot | ⟨hbj, hBjnot⟩⟩ | ⟨j, _, h4⟩)
                · exact hXY_pair h1
                · exact hXA ⟨j, h2⟩
                · exact hXnot (Finset.mem_union_left _ hXT)
                · have hij : j = i := by
                    rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;> rcases hjAY with ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩
                    · exact mbiasA_inj hXY (hP'.symm.trans hP)
                    · exact absurd (hP'.symm.trans hP) (mbiasA_ne_Y hXY i).symm
                    · exact absurd (hQ'.symm.trans hQ) (mbiasA_ne_Y hXY i).symm
                    · exact mbiasA_inj hXY (hQ'.symm.trans hQ)
                  subst hij
                  exact hBjnot (Finset.mem_union_right _ (Finset.singleton_subset_iff.mp hsub))
                · rcases hAYi with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
                  rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact mbiasA_ne_X hXY i (hP.symm.trans h1)
                  · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                  · exact mbiasA_ne_Y hXY i (hP.symm.trans h1)
                  · exact mbiasA_ne_B hXY i j (hP.symm.trans h1)
                  · exact hXY (h1.symm.trans hP)
                  · exact mbiasA_ne_X hXY i (hQ.symm.trans h2)
                  · exact mbiasA_ne_B hXY i j (hQ.symm.trans h2)
                  · exact mbiasB_ne_Y hXY j (h1.symm.trans hP)
            · rw [Finset.disjoint_singleton_left]
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
              rintro (h1 | h2 | hT | hX | hY)
              · rcases hAYi with ⟨hP, _⟩ | ⟨hP, _⟩
                · exact mbiasA_ne_B hXY i i (h1.trans hP).symm
                · exact mbiasB_ne_Y hXY i (h1.trans hP)
              · rcases hAYi with ⟨_, hQ⟩ | ⟨_, hQ⟩
                · exact mbiasB_ne_Y hXY i (h2.trans hQ)
                · exact mbiasA_ne_B hXY i i (h2.trans hQ).symm
              · exact hBnT hT
              · exact mbiasB_ne_X hXY i hX
              · exact mbiasB_ne_Y hXY i hY
          refine ⟨fun b => ?_, {∅}, {{mbiasB hXY i}}, fun b => ?_⟩
          · by_cases h : b i = false ∨ mbiasB hXY i ∈ q.cond
            · rw [hL_false b h, Finset.card_singleton]
            · push_neg at h
              rw [hL_true b (Bool.eq_true_of_not_eq_false h.1) h.2, Finset.card_singleton]
          · by_cases h : b i = false ∨ mbiasB hXY i ∈ q.cond
            · exact Or.inl (hL_false b h)
            · push_neg at h
              exact Or.inr (hL_true b (Bool.eq_true_of_not_eq_false h.1) h.2)
        · -- `X ∉ q.cond`: unblockable for every `b` since `X ∈ descXY`!
          have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = ∅ := by
            intro b
            apply Finset.eq_empty_of_forall_notMem
            intro C hC
            have hblock := ((mem_minPrimarySets _ X Y).mp hC).1
            have hXnC : X ∉ C := fun h => Finset.disjoint_left.mp hblock.1 h
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (by rw [hdesc_eq b]; simp))))
            apply hblock.2
            rw [harc_char b hPQ]
            exact Or.inr (Or.inr (Or.inl ⟨i, hAYi, Or.inl (by simp [hXT, hXnC])⟩))
          exact ⟨fun b => by rw [hL_eq b, Finset.card_empty]; omega, ∅, ∅, fun b => Or.inl (hL_eq b)⟩
      · by_cases hBpair : ∃ i, (P = X ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = X) ∨
            (P = Y ∧ Q = mbiasB hXY i) ∨ (P = mbiasB hXY i ∧ Q = Y)
        · rcases hBpair with ⟨i, hBi_pair⟩
          have hL_false : ∀ b : Fin (mbiasK n) → Bool, b i = false →
              MinPrimarySets (mbiasDAG hXY b) X Y q = ∅ := by
            intro b hbf
            apply Finset.eq_empty_of_forall_notMem
            intro C hC
            apply ((mem_minPrimarySets _ X Y).mp hC).1.2
            rw [harc_char b hPQ]
            exact Or.inr (Or.inr (Or.inr ⟨i, hbf, hBi_pair⟩))
          have hL_true : ∀ b : Fin (mbiasK n) → Bool, b i = true →
              MinPrimarySets (mbiasDAG hXY b) X Y q = {∅} := by
            intro b hbt
            apply hsingle_or_empty b ∅ _ (Finset.disjoint_empty_left _)
            intro C
            unfold IsAdmissibleBlocker
            rw [hdesc_eq b, harc_char b hPQ]
            constructor
            · intro ⟨hdisj, _⟩; exact ⟨hdisj, Finset.empty_subset _⟩
            · intro ⟨hdisj, _⟩
              refine ⟨hdisj, ?_⟩
              rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, h3, _⟩ | ⟨j, hbj, h4⟩)
              · exact hXY_pair h1
              · exact hXA ⟨j, h2⟩
              · exact hAY ⟨j, h3⟩
              · have hij : j = i := by
                  rcases hBi_pair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
                  rcases h4 with ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ <;>
                  first
                  | exact mbiasB_inj hXY (hQ'.symm.trans hQ)
                  | exact mbiasB_inj hXY (hP'.symm.trans hP)
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_X hXY j)
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_X hXY i).symm
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_Y hXY j)
                  | exact absurd (hP'.symm.trans hP) (mbiasB_ne_Y hXY i).symm
                subst hij; rw [hbt] at hbj; cases hbj
          refine ⟨fun b => ?_, ∅, {∅}, fun b => ?_⟩
          · cases hb : b i
            · rw [hL_false b hb, Finset.card_empty]; omega
            · rw [hL_true b hb, Finset.card_singleton]
          · cases hb : b i
            · exact Or.inl (hL_false b hb)
            · exact Or.inr (hL_true b hb)
        · -- All other pairs: NO confounding arc for any `b` → `{∅}`!
          have hL_eq : ∀ b, MinPrimarySets (mbiasDAG hXY b) X Y q = {∅} := by
            intro b
            apply hsingle_or_empty b ∅ _ (Finset.disjoint_empty_left _)
            intro C
            unfold IsAdmissibleBlocker
            rw [hdesc_eq b, harc_char b hPQ]
            constructor
            · intro ⟨hdisj, _⟩; exact ⟨hdisj, Finset.empty_subset _⟩
            · intro ⟨hdisj, _⟩
              refine ⟨hdisj, ?_⟩
              rintro (⟨h1, _⟩ | ⟨j, h2⟩ | ⟨j, h3, _⟩ | ⟨j, _, h4⟩)
              · exact hXY_pair h1
              · exact hXA ⟨j, h2⟩
              · exact hAY ⟨j, h3⟩
              · exact hBpair ⟨j, h4⟩
          exact ⟨fun b => by rw [hL_eq b, Finset.card_singleton], {∅}, {∅}, fun b => Or.inl (hL_eq b)⟩

end ParallelMBias

/-- Theorem B1(2): Stronger Model (i) impossibility for `ε ≥ 1/2` and `n ≥ 4`:
`η ≥ 1 - 2^(-⌊(n-2)/2⌋)` (for both oracle modes). -/
theorem model1_eps_ge_half_impossibility_ge4 (mode : OracleMode) {n : ℕ} (_hn : 4 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {ε η : ℝ} (hε : 1 / 2 ≤ ε) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    1 - ((2 ^ ((n - 2) / 2) : ℕ) : ℝ)⁻¹ ≤ η := by
  rcases hach with ⟨π, hπ⟩
  set k := mbiasK n
  -- For each `b : Fin k → Bool`, canonical valid oracle `O_b` (unique since `|L*| ≤ 1`!)
  let O_of : (Fin k → Bool) → Query n → Answer n mode := fun b q =>
    match mode with
    | .familySet => MinPrimarySets (mbiasDAG hXY b) X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets (mbiasDAG hXY b) X Y q)
  have hO_valid : ∀ b, IsValidOracle mode (mbiasDAG hXY b) X Y (O_of b) := by
    intro b
    cases mode with
    | familySet => intro q; rfl
    | singleSet =>
      intro q
      exact extractPrimary_valid .familySet (mbiasDAG hXY b) X Y (fun _ => rfl) q
  -- For each query `q`, `O_of b q` takes at most 2 values `v₀ q, v₁ q` across all `b`!
  have htwo : ∀ q : Query n, ∃ v₀ v₁ : Answer n mode, ∀ b, O_of b q = v₀ ∨ O_of b q = v₁ := by
    intro q
    rcases (mbiasDAG_oracle_le_two hXY q).2 with ⟨L₀, L₁, hL⟩
    cases mode with
    | familySet => exact ⟨L₀, L₁, hL⟩
    | singleSet =>
      refine ⟨extractPrimary .familySet L₀, extractPrimary .familySet L₁, fun b => ?_⟩
      rcases hL b with h0 | h1
      · exact Or.inl (by dsimp [O_of]; rw [h0])
      · exact Or.inr (by dsimp [O_of]; rw [h1])
  -- Define single shared memoryless channel `K_unif` putting `1/2` on `v₀` and `1/2` on `v₁` (if distinct)
  let K_unif : Query n → PMF_fin (Answer n mode) := fun q =>
    let v₀ := (htwo q).choose
    let v₁ := (htwo q).choose_spec.choose
    if hne : v₀ ≠ v₁ then
      PMF_fin.twoPoint v₀ v₁ hne (1 / 2) (by norm_num) (by norm_num)
    else PMF_fin.dirac v₀
  let N_unif := memNoise K_unif
  have hN_obeys : ∀ b, ObeysModel1 (O_of b) ε N_unif := by
    intro b hist q
    dsimp [N_unif, memNoise, K_unif]
    set v₀ := (htwo q).choose
    set v₁ := (htwo q).choose_spec.choose
    have hmem : O_of b q = v₀ ∨ O_of b q = v₁ := (htwo q).choose_spec.choose_spec b
    by_cases hne : v₀ ≠ v₁
    · rw [dif_pos hne]
      rcases hmem with h0 | h1
      · rw [h0]; simp only [PMF_fin.twoPoint, v₀, ite_true]; linarith
      · rw [h1]; simp only [PMF_fin.twoPoint, v₀, v₁, if_neg hne.symm, ite_true]; linarith
    · rw [dif_neg hne]
      have heq : O_of b q = v₀ := hmem.elim id (fun h => h.trans (not_ne_iff.mp hne).symm)
      rw [heq]; simp only [PMF_fin.dirac, v₀, ite_true, sub_self]; linarith
  -- Pairwise-disjoint winning events over `Finset.univ : Finset (Fin k → Bool)`
  have hdisj : ∀ b₁ ∈ (Finset.univ : Finset (Fin k → Bool)),
      ∀ b₂ ∈ (Finset.univ : Finset (Fin k → Bool)), b₁ ≠ b₂ →
      ∀ out, ¬ (Correct (mbiasDAG hXY b₁) X Y out ∧ Correct (mbiasDAG hXY b₂) X Y out) := by
    intro b₁ _ b₂ _ hne out ⟨h1, h2⟩
    rcases h1 with ⟨_, S₁, hV₁, hout₁⟩ | ⟨hnA, _⟩
    · rcases h2 with ⟨_, S₂, hV₂, hout₂⟩ | ⟨hnA, _⟩
      · rw [hout₁] at hout₂
        have hS : S₁ = S₂ := Option.some.inj hout₂
        subst hS
        apply hne
        funext i
        have hi₁ := (mbiasDAG_valid_recovers_bit hXY b₁ hV₁ i).2
        have hi₂ := (mbiasDAG_valid_recovers_bit hXY b₂ hV₂ i).2
        have hiff : b₁ i = true ↔ b₂ i = true := hi₁.symm.trans hi₂
        cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
      · exact hnA ⟨mbiasTargetSet hXY b₂, mbiasDAG_target_valid hXY b₂⟩
    · exact hnA ⟨mbiasTargetSet hXY b₁, mbiasDAG_target_valid hXY b₁⟩
  have hwin : ∀ b ∈ (Finset.univ : Finset (Fin k → Bool)),
      1 - η ≤ evalRand π N_unif (Correct (mbiasDAG hXY b) X Y) :=
    fun b _ => hπ (3 * k) (mbiasDAG hXY b) (mbiasDAG_no_Y_to_X hXY b) (O_of b) (hO_valid b) N_unif (hN_obeys b)
  have hlb := pigeonhole_lower_bound Finset.univ Finset.univ_nonempty
    (fun b => Correct (mbiasDAG hXY b) X Y) hdisj π N_unif hwin
  have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rwa [hcard] at hlb

/-- Theorem B1(1): Model (i) impossibility for `ε ≥ 1/2` and ALL `n ≥ 2`: `η ≥ 1/2`. -/
theorem model1_eps_ge_half_impossibility (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {ε η : ℝ} (hε : 1 / 2 ≤ ε) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    1 / 2 ≤ η := by
  rcases hach with ⟨π, hπ⟩
  -- Works uniformly for ALL `n ≥ 2` using the 2-graph pair `G₀ := chainDAG ∅` (`A = {∅}`) vs `G₁ := unadjChainDAG` (`A = ∅`)!
  let G₀ := chainDAG X Y hXY ∅ (Finset.empty_subset _)
  let G₁ := unadjChainDAG X Y hXY
  let O₀ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₀ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₀ X Y q)
  let O₁ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₁ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₁ X Y q)
  have hO₀ : IsValidOracle mode G₀ X Y O₀ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₀ X Y (fun _ => rfl) q
    · rfl
  have hO₁ : IsValidOracle mode G₁ X Y O₁ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₁ X Y (fun _ => rfl) q
    · rfl
  let K_mid : Query n → PMF_fin (Answer n mode) := fun q =>
    if hne : O₀ q ≠ O₁ q then
      PMF_fin.twoPoint (O₀ q) (O₁ q) hne (1 / 2) (by norm_num) (by norm_num)
    else PMF_fin.dirac (O₀ q)
  let N_mid := memNoise K_mid
  have hN₀ : ObeysModel1 O₀ ε N_mid := by
    intro hist q; dsimp [N_mid, memNoise, K_mid]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dif_pos hne]; simp only [PMF_fin.twoPoint, ite_true]; linarith
    · rw [dif_neg hne]; simp only [PMF_fin.dirac, ite_true, sub_self]; linarith
  have hN₁ : ObeysModel1 O₁ ε N_mid := by
    intro hist q; dsimp [N_mid, memNoise, K_mid]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dif_pos hne]; simp only [PMF_fin.twoPoint, if_neg hne.symm, ite_true]; linarith
    · rw [dif_neg hne, ← not_ne_iff.mp hne]; simp only [PMF_fin.dirac, ite_true, sub_self]; linarith
  have hw0 := hπ 0 G₀ (chainDAG_no_Y_to_X X Y hXY ∅ _) O₀ hO₀ N_mid hN₀
  have hw1 := hπ 1 G₁ (unadjChainDAG_no_Y_to_X X Y hXY) O₁ hO₁ N_mid hN₁
  have hdisj : ∀ b₁ ∈ (Finset.univ : Finset Bool), ∀ b₂ ∈ (Finset.univ : Finset Bool),
      b₁ ≠ b₂ → ∀ out, ¬ ((if b₁ then Correct G₀ X Y out else Correct G₁ X Y out) ∧
        (if b₂ then Correct G₀ X Y out else Correct G₁ X Y out)) := by
    intro b₁ _ b₂ _ hne out ⟨h1, h2⟩
    have hcontra : Correct G₀ X Y out → Correct G₁ X Y out → False := by
      intro hc0 hc1
      rcases hc0 with ⟨_, S, _, hout⟩ | ⟨hnA, _⟩
      · rcases hc1 with ⟨hA1, _⟩ | ⟨_, hnone⟩
        · exact unadjChainDAG_not_adjustable X Y hXY hA1
        · rw [hout] at hnone; cases hnone
      · exact hnA ⟨∅, (chainDAG_valid_iff X Y ∅).mpr rfl⟩
    cases b₁ <;> cases b₂
    · exact hne rfl
    · exact hcontra h2 h1
    · exact hcontra h1 h2
    · exact hne rfl
  have hlb := pigeonhole_lower_bound (Finset.univ : Finset Bool) Finset.univ_nonempty
    (fun b out => if b then Correct G₀ X Y out else Correct G₁ X Y out) hdisj π N_mid
    (fun b _ => by cases b with | false => exact hw1 | true => exact hw0)
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat] at hlb
  linarith

end ImpossibilityFamilies

/-!
## Section 5: Elementary Adaptive KL/TV Tree Bounds, Bipartite-Star Bridges & Ω(n²) Lower Bound
-/

section AdaptiveKLAndBridges

/-- Binary KL divergence `kl0(p, q) = p * ln(p / q) + (1 - p) * ln((1 - p) / (1 - q))`
(using exact `rlog`, where `rlog 0 = 0`). -/
noncomputable def kl0 (p q : ℝ) : ℝ :=
  p * rlog (p / q) + (1 - p) * rlog ((1 - p) / (1 - q))

/-- Symmetric binary KL divergence `dKL(ε) = (1 - 2ε) * ln((1 - ε) / ε)`. -/
noncomputable def dKL (ε : ℝ) : ℝ :=
  (1 - 2 * ε) * rlog ((1 - ε) / ε)

lemma kl0_symm_eq_dKL {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    kl0 (1 - ε) ε = dKL ε := by
  unfold kl0 dKL
  have h1ε : 0 < 1 - ε := by linarith
  have hsub : 1 - (1 - ε) = ε := by ring
  rw [hsub]
  have hinv : ε / (1 - ε) = ((1 - ε) / ε)⁻¹ := by field_simp
  rw [hinv, rlog_inv (div_pos h1ε hε0)]
  ring

lemma dKL_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : 0 < dKL ε := by
  unfold dKL
  have h1 : 0 < 1 - 2 * ε := by linarith
  have hgt : 1 < (1 - ε) / ε := by
    rw [one_lt_div hε0]; linarith
  exact mul_pos h1 (rlog_pos hgt)

/-- Total variation distance on finite PMFs. -/
noncomputable def tv {Ans : Type*} [Fintype Ans] (p q : PMF_fin Ans) : ℝ :=
  (1 / 2) * ∑ a : Ans, |p.prob a - q.prob a|

/-- Expected number of hits of query predicate `S_hit` by a deterministic tree under memoryless `K`. -/
noncomputable def expHits {Q Ans Out : Type*} [Fintype Ans]
    (S_hit : Q → Prop) (K : Q → PMF_fin Ans) : DetProtocol Q Ans Out → ℝ
  | .halt _ => 0
  | .ask q cont =>
      (if S_hit q then (1 : ℝ) else 0) +
      ∑ a : Ans, (K q).prob a * expHits S_hit K (cont a)

/-- Expected number of hits of query predicate `S_hit` by a randomized protocol under memoryless `K`. -/
noncomputable def expHitsRand {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (S_hit : Q → Prop) (K : Q → PMF_fin Ans) (π : RandProtocol Q Ans Out B) : ℝ :=
  ∑ i : Fin π.numCoins, π.weights.prob i * expHits S_hit K (π.tree i)

/-! ### Lemma L5.1: Finite Log-Sum Inequality & Zero-Calculus Bregman Monotonicity -/

lemma log_sum_ineq {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (hsupp : ∀ x, 0 < u x → 0 < v x) :
    (∑ x, u x) * rlog ((∑ x, u x) / (∑ x, v x)) ≤ ∑ x, u x * rlog (u x / v x) := by
  set U := ∑ x, u x
  set V := ∑ x, v x
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun x _ => hu x)
  rcases eq_or_lt_of_le hU0 with hUeq | hUpos
  · have hU_zero : U = 0 := hUeq.symm
    have hall0 : ∀ x, u x = 0 := by
      intro x
      have hle : u x ≤ U := Finset.single_le_sum (fun y _ => hu y) (Finset.mem_univ x)
      linarith [hu x]
    rw [hU_zero, zero_mul]
    have hsum0 : ∑ x, u x * rlog (u x / v x) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hall0 x, zero_mul])
    linarith
  · -- Since `U > 0`, some `u x₀ > 0`, hence `v x₀ > 0`, so `V > 0`.
    have hex : ∃ x₀, 0 < u x₀ := by
      by_contra h
      push_neg at h
      have h0 : U = 0 := Finset.sum_eq_zero (fun x _ => le_antisymm (h x) (hu x))
      linarith
    rcases hex with ⟨x₀, hx₀⟩
    have hVpos : 0 < V := lt_of_lt_of_le (hsupp x₀ hx₀)
      (Finset.single_le_sum (fun y _ => hv y) (Finset.mem_univ x₀))
    have hterm : ∀ x : ι,
        u x * rlog (U / V) - u x * rlog (u x / v x) ≤ (U / V) * v x - u x := by
      intro x
      rcases eq_or_lt_of_le (hu x) with hux0 | huxpos
      · rw [← hux0, zero_mul, zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg (le_of_lt hUpos) (le_of_lt hVpos)) (hv x)
      · have hvxpos : 0 < v x := hsupp x huxpos
        have htpos : 0 < (U * v x) / (V * u x) := div_pos (mul_pos hUpos hvxpos) (mul_pos hVpos huxpos)
        have hlog_eq : rlog (U / V) - rlog (u x / v x) = rlog ((U * v x) / (V * u x)) := by
          rw [rlog_div hUpos hVpos, rlog_div huxpos hvxpos,
              rlog_div (mul_pos hUpos hvxpos) (mul_pos hVpos huxpos),
              rlog_mul hUpos hvxpos, rlog_mul hVpos huxpos]
          ring
        have hstep : rlog ((U * v x) / (V * u x)) ≤ (U * v x) / (V * u x) - 1 :=
          rlog_le_sub_one htpos
        have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hstep) (le_of_lt huxpos)
        have hlhs : u x * (rlog (U / V) - rlog (u x / v x)) = u x * rlog (U / V) - u x * rlog (u x / v x) := by ring
        have hrhs : u x * ((U * v x) / (V * u x) - 1) = (U / V) * v x - u x := by
          have hune : u x ≠ 0 := ne_of_gt huxpos
          have hVne : V ≠ 0 := ne_of_gt hVpos
          field_simp
        linarith
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hUV : (U / V) * V = U := div_mul_cancel₀ U (ne_of_gt hVpos)
    linarith

lemma kl0_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ kl0 p q := by
  let u : Bool → ℝ := fun b => if b then p else 1 - p
  let v : Bool → ℝ := fun b => if b then q else 1 - q
  have h := log_sum_ineq u v
    (fun b => by cases b <;> dsimp [u] <;> linarith)
    (fun b => by cases b <;> dsimp [v] <;> linarith)
    (fun b _ => by cases b <;> dsimp [v] <;> linarith)
  have hU : ∑ b : Bool, u b = 1 := by simp [u]
  have hV : ∑ b : Bool, v b = 1 := by simp [v]
  have hrhs : ∑ b : Bool, u b * rlog (u b / v b) = kl0 p q := by
    simp [u, v, kl0]
  rw [hU, hV, div_one, rlog_one, mul_zero, hrhs] at h
  exact h

/-- Zero-calculus Bregman monotonicity of `kl0`: for `0 < q ≤ η < 1/2` and `1 - η ≤ p < 1`,
`dKL η ≤ kl0 p q`. -/
lemma kl0_mono_bregman {p q η : ℝ} (hq0 : 0 < q) (hqη : q ≤ η) (hη : η < 1 / 2)
    (hpη : 1 - η ≤ p) (hp1 : p < 1) :
    dKL η ≤ kl0 p q := by
  set p₀ := 1 - η
  set q₀ := η
  have hη0 : 0 < η := lt_of_lt_of_le hq0 hqη
  have hη1 : η < 1 := by linarith
  have hp₀0 : 0 < p₀ := by linarith
  have hp₀1 : p₀ < 1 := by linarith
  have hq₀0 : 0 < q₀ := hη0
  have hq₀1 : q₀ < 1 := hη1
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h1p₀ : 0 < 1 - p₀ := by linarith
  have h1q₀ : 0 < 1 - q₀ := by linarith
  -- Step 1: `kl0 p₀ q ≤ kl0 p q` via exact Bregman 3-point identity
  have hstep1 : kl0 p₀ q ≤ kl0 p q := by
    have hid : kl0 p q - kl0 p₀ q =
        kl0 p p₀ + (p - p₀) * rlog ((p₀ * (1 - q)) / (q * (1 - p₀))) := by
      unfold kl0
      rw [rlog_div hp0 hq0, rlog_div h1p h1q, rlog_div hp₀0 hq0, rlog_div h1p₀ h1q,
          rlog_div hp0 hp₀0, rlog_div h1p h1p₀,
          rlog_div (mul_pos hp₀0 h1q) (mul_pos hq0 h1p₀),
          rlog_mul hp₀0 h1q, rlog_mul hq0 h1p₀]
      ring
    have hkl_nn : 0 ≤ kl0 p p₀ := kl0_nonneg hp0 hp1 hp₀0 hp₀1
    have hrat_gt : 1 < (p₀ * (1 - q)) / (q * (1 - p₀)) := by
      rw [one_lt_div (mul_pos hq0 h1p₀)]
      nlinarith
    have hlog_pos : 0 < rlog ((p₀ * (1 - q)) / (q * (1 - p₀))) := rlog_pos hrat_gt
    have hprod_nn : 0 ≤ (p - p₀) * rlog ((p₀ * (1 - q)) / (q * (1 - p₀))) :=
      mul_nonneg (by linarith) (le_of_lt hlog_pos)
    linarith
  -- Step 2: `kl0 p₀ q₀ ≤ kl0 p₀ q` via `rlog (1/t) ≥ 1 - t`
  have hstep2 : kl0 p₀ q₀ ≤ kl0 p₀ q := by
    have hid : kl0 p₀ q - kl0 p₀ q₀ =
        p₀ * rlog (q₀ / q) + (1 - p₀) * rlog ((1 - q₀) / (1 - q)) := by
      unfold kl0
      rw [rlog_div hp₀0 hq0, rlog_div h1p₀ h1q, rlog_div hp₀0 hq₀0, rlog_div h1p₀ h1q₀,
          rlog_div hq₀0 hq0, rlog_div h1q₀ h1q]
      ring
    have h1 : 1 - q / q₀ ≤ rlog (q₀ / q) := by
      have hinv : q₀ / q = (q / q₀)⁻¹ := by field_simp
      rw [hinv, rlog_inv (div_pos hq0 hq₀0)]
      linarith [rlog_le_sub_one (div_pos hq0 hq₀0)]
    have h2 : 1 - (1 - q) / (1 - q₀) ≤ rlog ((1 - q₀) / (1 - q)) := by
      have hinv : (1 - q₀) / (1 - q) = ((1 - q) / (1 - q₀))⁻¹ := by field_simp
      rw [hinv, rlog_inv (div_pos h1q h1q₀)]
      linarith [rlog_le_sub_one (div_pos h1q h1q₀)]
    have hcomb : p₀ * (1 - q / q₀) + (1 - p₀) * (1 - (1 - q) / (1 - q₀)) =
        (q₀ - q) * (p₀ - q₀) / (q₀ * (1 - q₀)) := by
      have hq₀ne : q₀ ≠ 0 := ne_of_gt hq₀0
      have h1q₀ne : 1 - q₀ ≠ 0 := ne_of_gt h1q₀
      field_simp; ring
    have hcomb_nn : 0 ≤ (q₀ - q) * (p₀ - q₀) / (q₀ * (1 - q₀)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (le_of_lt hq₀0) (le_of_lt h1q₀))
    have hmul1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp₀0)
    have hmul2 := mul_le_mul_of_nonneg_left h2 (le_of_lt h1p₀)
    linarith
  rw [← kl0_symm_eq_dKL hη0 hη1]
  exact le_trans hstep2 hstep1

/-! ### Lemma L5.2: Same-Support Invariance & Adaptive KL Tree Bound -/

lemma same_support_evalProbAt {Q Ans Out : Type*} [Fintype Ans]
    (K₀ K₁ : Q → PMF_fin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, 0 < evalProbAt hist P (memNoise K₀) E ↔ 0 < evalProbAt hist P (memNoise K₁) E := by
  induction P with
  | halt out =>
    intro hist; simp [evalProbAt]
  | ask q cont ih =>
    intro hist
    unfold evalProbAt memNoise
    have hpos_iff : ∀ (K : Q → PMF_fin Ans) (f : Ans → ℝ),
        (∀ a, 0 ≤ f a) →
        (0 < ∑ a : Ans, (K q).prob a * f a ↔ ∃ a : Ans, 0 < (K q).prob a ∧ 0 < f a) := by
      intro K f hf
      constructor
      · intro hsum
        by_contra hno
        push_neg at hno
        have hzero : ∑ a : Ans, (K q).prob a * f a = 0 := by
          apply Finset.sum_eq_zero; intro a _
          rcases eq_or_lt_of_le ((K q).nonneg a) with hKa | hKa
          · rw [← hKa, zero_mul]
          · rw [le_antisymm (hno a hKa) (hf a), mul_zero]
        linarith
      · rintro ⟨a, hKa, hfa⟩
        exact lt_of_lt_of_le (mul_pos hKa hfa)
          (Finset.single_le_sum (fun x _ => mul_nonneg ((K q).nonneg x) (hf x)) (Finset.mem_univ a))
    rw [hpos_iff K₀ _ (fun a => evalProbAt_nonneg _ _ _ _),
        hpos_iff K₁ _ (fun a => evalProbAt_nonneg _ _ _ _)]
    constructor
    · rintro ⟨a, h1, h2⟩; exact ⟨a, (hsym q a).mp h1, (ih a _).mp h2⟩
    · rintro ⟨a, h1, h2⟩; exact ⟨a, (hsym q a).mpr h1, (ih a _).mpr h2⟩

lemma same_support_evalRand {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (K₀ K₁ : Q → PMF_fin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (π : RandProtocol Q Ans Out B) (E : Out → Prop) :
    0 < evalRand π (memNoise K₀) E ↔ 0 < evalRand π (memNoise K₁) E := by
  unfold evalRand evalProb
  have hpos_iff : ∀ (K : Q → PMF_fin Ans),
      (0 < ∑ i : Fin π.numCoins, π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K) E ↔
        ∃ i : Fin π.numCoins, 0 < π.weights.prob i ∧ 0 < evalProbAt [] (π.tree i) (memNoise K) E) := by
    intro K
    constructor
    · intro hsum
      by_contra hno
      push_neg at hno
      have hzero : ∑ i : Fin π.numCoins, π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K) E = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rcases eq_or_lt_of_le (π.weights.nonneg i) with hwi | hwi
        · rw [← hwi, zero_mul]
        · rw [le_antisymm (hno i hwi) (evalProbAt_nonneg _ _ _ _), mul_zero]
      linarith
    · rintro ⟨i, hwi, hfi⟩
      exact lt_of_lt_of_le (mul_pos hwi hfi)
        (Finset.single_le_sum (fun j _ => mul_nonneg (π.weights.nonneg j) (evalProbAt_nonneg _ _ _ _)) (Finset.mem_univ i))
  rw [hpos_iff K₀, hpos_iff K₁]
  constructor
  · rintro ⟨i, hw, hp⟩; exact ⟨i, hw, (same_support_evalProbAt K₀ K₁ hsym (π.tree i) E []).mp hp⟩
  · rintro ⟨i, hw, hp⟩; exact ⟨i, hw, (same_support_evalProbAt K₀ K₁ hsym (π.tree i) E []).mpr hp⟩

lemma adaptive_kl_tree_bound {Q Ans Out : Type*} [Fintype Ans]
    (K₀ K₁ : Q → PMF_fin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (S_hit : Q → Prop) {D : ℝ} (_hD : 0 ≤ D)
    (hstep : ∀ q, ∑ a : Ans, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a) ≤
      (if S_hit q then (1 : ℝ) else 0) * D)
    (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, kl0 (evalProbAt hist P (memNoise K₀) E) (evalProbAt hist P (memNoise K₁) E) ≤
      D * expHits S_hit K₀ P := by
  induction P with
  | halt out =>
    intro hist
    simp only [evalProbAt, expHits, mul_zero, kl0]
    by_cases hE : E out
    · simp [hE, rlog_one, rlog_zero]
    · simp [hE, rlog_one, rlog_zero]
  | ask q cont ih =>
    intro hist
    unfold evalProbAt expHits
    rw [show memNoise K₀ hist q = K₀ q from rfl, show memNoise K₁ hist q = K₁ q from rfl]
    set p_a : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₀) E
    set q_a : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₁) E
    have hp_nn : ∀ a, 0 ≤ p_a a := fun a => evalProbAt_nonneg _ _ _ _
    have hp_le1 : ∀ a, p_a a ≤ 1 := fun a => evalProbAt_le_one _ _ _ _
    have hq_nn : ∀ a, 0 ≤ q_a a := fun a => evalProbAt_nonneg _ _ _ _
    have hq_le1 : ∀ a, q_a a ≤ 1 := fun a => evalProbAt_le_one _ _ _ _
    have hsupp_pos : ∀ a, 0 < p_a a → 0 < q_a a := fun a h =>
      (same_support_evalProbAt K₀ K₁ hsym (cont a) E ((q, a) :: hist)).mp h
    have hsupp_compl : ∀ a, 0 < 1 - p_a a → 0 < 1 - q_a a := by
      intro a h
      have h1 : 1 - p_a a = evalProbAt ((q, a) :: hist) (cont a) (memNoise K₀) (fun x => ¬ E x) := by
        linarith [evalProbAt_add_compl ((q, a) :: hist) (cont a) (memNoise K₀) E]
      have h2 : 1 - q_a a = evalProbAt ((q, a) :: hist) (cont a) (memNoise K₁) (fun x => ¬ E x) := by
        linarith [evalProbAt_add_compl ((q, a) :: hist) (cont a) (memNoise K₁) E]
      rw [h2]; rw [h1] at h
      exact (same_support_evalProbAt K₀ K₁ hsym (cont a) (fun x => ¬ E x) ((q, a) :: hist)).mp h
    -- Express `1 - ∑ K_i * f_i = ∑ K_i * (1 - f_i)`
    have h1sub : ∀ (K : Q → PMF_fin Ans) (f : Ans → ℝ),
        1 - ∑ a : Ans, (K q).prob a * f a = ∑ a : Ans, (K q).prob a * (1 - f a) := by
      intro K f
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (K q).sum_eq_one]
    unfold kl0
    rw [h1sub K₀ p_a, h1sub K₁ q_a]
    have hls1 := log_sum_ineq (fun a => (K₀ q).prob a * p_a a) (fun a => (K₁ q).prob a * q_a a)
      (fun a => mul_nonneg ((K₀ q).nonneg a) (hp_nn a))
      (fun a => mul_nonneg ((K₁ q).nonneg a) (hq_nn a))
      (fun a h => by
        dsimp only at h
        have hK0 : 0 < (K₀ q).prob a := by
          by_contra hle; push_neg at hle
          have h0 : (K₀ q).prob a = 0 := le_antisymm hle ((K₀ q).nonneg a)
          rw [h0, zero_mul] at h; exact lt_irrefl 0 h
        have hp0 : 0 < p_a a := by
          by_contra hle; push_neg at hle
          have h0 : p_a a = 0 := le_antisymm hle (hp_nn a)
          rw [h0, mul_zero] at h; exact lt_irrefl 0 h
        exact mul_pos ((hsym q a).mp hK0) (hsupp_pos a hp0))
    have hls2 := log_sum_ineq (fun a => (K₀ q).prob a * (1 - p_a a)) (fun a => (K₁ q).prob a * (1 - q_a a))
      (fun a => mul_nonneg ((K₀ q).nonneg a) (by linarith [hp_le1 a]))
      (fun a => mul_nonneg ((K₁ q).nonneg a) (by linarith [hq_le1 a]))
      (fun a h => by
        dsimp only at h
        have hK0 : 0 < (K₀ q).prob a := by
          by_contra hle; push_neg at hle
          have h0 : (K₀ q).prob a = 0 := le_antisymm hle ((K₀ q).nonneg a)
          rw [h0, zero_mul] at h; exact lt_irrefl 0 h
        have h1p0 : 0 < 1 - p_a a := by
          by_contra hle; push_neg at hle
          have h0 : 1 - p_a a = 0 := le_antisymm hle (by linarith [hp_le1 a])
          rw [h0, mul_zero] at h; exact lt_irrefl 0 h
        exact mul_pos ((hsym q a).mp hK0) (hsupp_compl a h1p0))
    -- Term-by-term chain-rule splitting identity
    have hsplit : ∀ a : Ans,
        ((K₀ q).prob a * p_a a) * rlog (((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a)) +
        ((K₀ q).prob a * (1 - p_a a)) * rlog (((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a))) =
        (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a) + (K₀ q).prob a * kl0 (p_a a) (q_a a) := by
      intro a
      rcases eq_or_lt_of_le ((K₀ q).nonneg a) with hK0 | hK0pos
      · rw [← hK0]; simp
      · have hK1pos : 0 < (K₁ q).prob a := (hsym q a).mp hK0pos
        have hpart1 : ((K₀ q).prob a * p_a a) * rlog (((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a)) =
            (K₀ q).prob a * p_a a * rlog ((K₀ q).prob a / (K₁ q).prob a) +
            (K₀ q).prob a * (p_a a * rlog (p_a a / q_a a)) := by
          rcases eq_or_lt_of_le (hp_nn a) with hp0 | hppos
          · rw [← hp0]; simp
          · have hqpos : 0 < q_a a := hsupp_pos a hppos
            have hdiv : ((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a) =
                ((K₀ q).prob a / (K₁ q).prob a) * (p_a a / q_a a) := mul_div_mul_comm _ _ _ _
            rw [hdiv, rlog_mul (div_pos hK0pos hK1pos) (div_pos hppos hqpos)]
            ring
        have hpart2 : ((K₀ q).prob a * (1 - p_a a)) * rlog (((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a))) =
            (K₀ q).prob a * (1 - p_a a) * rlog ((K₀ q).prob a / (K₁ q).prob a) +
            (K₀ q).prob a * ((1 - p_a a) * rlog ((1 - p_a a) / (1 - q_a a))) := by
          rcases eq_or_lt_of_le (sub_nonneg.mpr (hp_le1 a)) with h1p0 | h1ppos
          · rw [← h1p0]; simp
          · have h1qpos : 0 < 1 - q_a a := hsupp_compl a h1ppos
            have hdiv : ((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a)) =
                ((K₀ q).prob a / (K₁ q).prob a) * ((1 - p_a a) / (1 - q_a a)) := mul_div_mul_comm _ _ _ _
            rw [hdiv, rlog_mul (div_pos hK0pos hK1pos) (div_pos h1ppos h1qpos)]
            ring
        rw [hpart1, hpart2]; unfold kl0; ring
    have hih_sum : ∑ a : Ans, (K₀ q).prob a * kl0 (p_a a) (q_a a) ≤
        D * ∑ a : Ans, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have h1 := mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((K₀ q).nonneg a)
      linarith
    have hstep_q := hstep q
    calc (∑ a, (K₀ q).prob a * p_a a) * rlog ((∑ a, (K₀ q).prob a * p_a a) / (∑ a, (K₁ q).prob a * q_a a)) +
          (∑ a, (K₀ q).prob a * (1 - p_a a)) * rlog ((∑ a, (K₀ q).prob a * (1 - p_a a)) / (∑ a, (K₁ q).prob a * (1 - q_a a)))
        ≤ ∑ a, ((K₀ q).prob a * p_a a * rlog (((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a)) +
            (K₀ q).prob a * (1 - p_a a) * rlog (((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a)))) := by
          rw [Finset.sum_add_distrib]; linarith
      _ = (∑ a, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a)) +
          (∑ a, (K₀ q).prob a * kl0 (p_a a) (q_a a)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun a _ => hsplit a)
      _ ≤ (if S_hit q then (1 : ℝ) else 0) * D +
          D * ∑ a, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by linarith
      _ = D * ((if S_hit q then (1 : ℝ) else 0) + ∑ a, (K₀ q).prob a * expHits S_hit K₀ (cont a)) := by ring

lemma adaptive_kl_rand_bound {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (K₀ K₁ : Q → PMF_fin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (S_hit : Q → Prop) {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ q, ∑ a : Ans, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a) ≤
      (if S_hit q then (1 : ℝ) else 0) * D)
    (π : RandProtocol Q Ans Out B) (E : Out → Prop) :
    kl0 (evalRand π (memNoise K₀) E) (evalRand π (memNoise K₁) E) ≤
      D * expHitsRand S_hit K₀ π := by
  unfold evalRand evalProb expHitsRand kl0
  set p_i : Fin π.numCoins → ℝ := fun i => evalProbAt [] (π.tree i) (memNoise K₀) E
  set q_i : Fin π.numCoins → ℝ := fun i => evalProbAt [] (π.tree i) (memNoise K₁) E
  have h1sub : ∀ f : Fin π.numCoins → ℝ,
      1 - ∑ i : Fin π.numCoins, π.weights.prob i * f i = ∑ i : Fin π.numCoins, π.weights.prob i * (1 - f i) := by
    intro f; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, π.weights.sum_eq_one]
  rw [h1sub p_i, h1sub q_i]
  have hsupp_pos : ∀ i, 0 < p_i i → 0 < q_i i := fun i h =>
    (same_support_evalProbAt K₀ K₁ hsym (π.tree i) E []).mp h
  have hsupp_compl : ∀ i, 0 < 1 - p_i i → 0 < 1 - q_i i := by
    intro i h
    have h1 : 1 - p_i i = evalProbAt [] (π.tree i) (memNoise K₀) (fun x => ¬ E x) := by
      linarith [evalProbAt_add_compl [] (π.tree i) (memNoise K₀) E]
    have h2 : 1 - q_i i = evalProbAt [] (π.tree i) (memNoise K₁) (fun x => ¬ E x) := by
      linarith [evalProbAt_add_compl [] (π.tree i) (memNoise K₁) E]
    rw [h2]; rw [h1] at h
    exact (same_support_evalProbAt K₀ K₁ hsym (π.tree i) (fun x => ¬ E x) []).mp h
  have hls1 := log_sum_ineq (fun i => π.weights.prob i * p_i i) (fun i => π.weights.prob i * q_i i)
    (fun i => mul_nonneg (π.weights.nonneg i) (evalProbAt_nonneg _ _ _ _))
    (fun i => mul_nonneg (π.weights.nonneg i) (evalProbAt_nonneg _ _ _ _))
    (fun i h => by
      dsimp only at h
      have hw : 0 < π.weights.prob i := by
        by_contra hle; push_neg at hle
        rw [le_antisymm hle (π.weights.nonneg i), zero_mul] at h; exact lt_irrefl 0 h
      have hp : 0 < p_i i := by
        by_contra hle; push_neg at hle
        rw [le_antisymm hle (evalProbAt_nonneg _ _ _ _), mul_zero] at h; exact lt_irrefl 0 h
      exact mul_pos hw (hsupp_pos i hp))
  have hls2 := log_sum_ineq (fun i => π.weights.prob i * (1 - p_i i)) (fun i => π.weights.prob i * (1 - q_i i))
    (fun i => mul_nonneg (π.weights.nonneg i) (by linarith [evalProbAt_le_one [] (π.tree i) (memNoise K₀) E]))
    (fun i => mul_nonneg (π.weights.nonneg i) (by linarith [evalProbAt_le_one [] (π.tree i) (memNoise K₁) E]))
    (fun i h => by
      dsimp only at h
      have hw : 0 < π.weights.prob i := by
        by_contra hle; push_neg at hle
        rw [le_antisymm hle (π.weights.nonneg i), zero_mul] at h; exact lt_irrefl 0 h
      have h1p : 0 < 1 - p_i i := by
        by_contra hle; push_neg at hle
        rw [le_antisymm hle (by linarith [evalProbAt_le_one [] (π.tree i) (memNoise K₀) E]), mul_zero] at h
        exact lt_irrefl 0 h
      exact mul_pos hw (hsupp_compl i h1p))
  have hterm : ∀ i : Fin π.numCoins,
      π.weights.prob i * p_i i * rlog ((π.weights.prob i * p_i i) / (π.weights.prob i * q_i i)) +
      π.weights.prob i * (1 - p_i i) * rlog ((π.weights.prob i * (1 - p_i i)) / (π.weights.prob i * (1 - q_i i))) =
      π.weights.prob i * kl0 (p_i i) (q_i i) := by
    intro i
    rcases eq_or_lt_of_le (π.weights.nonneg i) with hw0 | hwpos
    · rw [← hw0]; simp
    · have hwne : π.weights.prob i ≠ 0 := ne_of_gt hwpos
      rw [mul_div_mul_left _ _ hwne, mul_div_mul_left _ _ hwne]
      unfold kl0; ring
  calc (∑ i, π.weights.prob i * p_i i) * rlog ((∑ i, π.weights.prob i * p_i i) / (∑ i, π.weights.prob i * q_i i)) +
        (∑ i, π.weights.prob i * (1 - p_i i)) * rlog ((∑ i, π.weights.prob i * (1 - p_i i)) / (∑ i, π.weights.prob i * (1 - q_i i)))
      ≤ ∑ i, (π.weights.prob i * p_i i * rlog ((π.weights.prob i * p_i i) / (π.weights.prob i * q_i i)) +
          π.weights.prob i * (1 - p_i i) * rlog ((π.weights.prob i * (1 - p_i i)) / (π.weights.prob i * (1 - q_i i)))) := by
        rw [Finset.sum_add_distrib]; linarith
    _ = ∑ i, π.weights.prob i * kl0 (p_i i) (q_i i) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ ≤ ∑ i, π.weights.prob i * (D * expHits S_hit K₀ (π.tree i)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (adaptive_kl_tree_bound K₀ K₁ hsym S_hit hD hstep (π.tree i) E []) (π.weights.nonneg i))
    _ = D * ∑ i, π.weights.prob i * expHits S_hit K₀ (π.tree i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)

/-! ### Theorem B1b: Impossibility of `η = 0` under Any Positive Noise `0 < ε < 1` -/

/-- Theorem B1b: For all `n ≥ 2`, `0 < ε < 1`, and finite budget `B`,
no randomized protocol achieves exact correctness (`η = 0`) under Model (i). -/
theorem model1_eta_zero_impossibility (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {B : ℕ} :
    ¬ AchievableModel1 mode n X Y ε 0 B := by
  rintro ⟨π, hπ⟩
  let G₀ := chainDAG X Y hXY ∅ (Finset.empty_subset _)
  let G₁ := unadjChainDAG X Y hXY
  let O₀ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₀ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₀ X Y q)
  let O₁ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₁ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₁ X Y q)
  have hO₀ : IsValidOracle mode G₀ X Y O₀ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₀ X Y (fun _ => rfl) q
    · rfl
  have hO₁ : IsValidOracle mode G₁ X Y O₁ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₁ X Y (fun _ => rfl) q
    · rfl
  let K₀ : Query n → PMF_fin (Answer n mode) := fun q =>
    if hne : O₀ q ≠ O₁ q then
      PMF_fin.twoPoint (O₀ q) (O₁ q) hne (1 - ε) (by linarith) (by linarith)
    else PMF_fin.dirac (O₀ q)
  let K₁ : Query n → PMF_fin (Answer n mode) := fun q =>
    if hne : O₀ q ≠ O₁ q then
      PMF_fin.twoPoint (O₀ q) (O₁ q) hne ε (le_of_lt hε0) (le_of_lt hε1)
    else PMF_fin.dirac (O₀ q)
  have hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a := by
    intro q a
    dsimp [K₀, K₁]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dif_pos hne, dif_pos hne]
      dsimp [PMF_fin.twoPoint]
      by_cases ha0 : a = O₀ q
      · rw [if_pos ha0, if_pos ha0]; constructor <;> intro _ <;> linarith
      · rw [if_neg ha0, if_neg ha0]
        by_cases ha1 : a = O₁ q
        · rw [if_pos ha1, if_pos ha1]; constructor <;> intro _ <;> linarith
        · rw [if_neg ha1, if_neg ha1]
    · rw [dif_neg hne, dif_neg hne]
  have hN₀ : ObeysModel1 O₀ ε (memNoise K₀) := by
    intro hist q; dsimp [memNoise, K₀]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dif_pos hne]; simp [PMF_fin.twoPoint]
    · rw [dif_neg hne]; simp [PMF_fin.dirac]; linarith
  have hN₁ : ObeysModel1 O₁ ε (memNoise K₁) := by
    intro hist q; dsimp [memNoise, K₁]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dif_pos hne]; simp [PMF_fin.twoPoint, hne.symm]
    · rw [dif_neg hne, ← not_ne_iff.mp hne]; simp [PMF_fin.dirac]; linarith
  have hw0 := hπ 0 G₀ (chainDAG_no_Y_to_X X Y hXY ∅ _) O₀ hO₀ (memNoise K₀) hN₀
  have hw1 := hπ 1 G₁ (unadjChainDAG_no_Y_to_X X Y hXY) O₁ hO₁ (memNoise K₁) hN₁
  -- Since `evalRand π K₀ (Correct G₀) = 1`, its complement has prob `0`, hence also `0` under `K₁`!
  have hcompl0 : evalRand π (memNoise K₀) (fun out => ¬ Correct G₀ X Y out) = 0 := by
    have hadd := evalRand_add_compl π (memNoise K₀) (Correct G₀ X Y)
    have hnn := evalRand_nonneg π (memNoise K₀) (fun out => ¬ Correct G₀ X Y out)
    linarith
  have hcompl1 : evalRand π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out) = 0 := by
    have hnn := evalRand_nonneg π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out)
    by_contra hne0
    have hpos1 : 0 < evalRand π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out) :=
      lt_of_le_of_ne hnn (Ne.symm hne0)
    have hpos0 := (same_support_evalRand K₀ K₁ hsym π (fun out => ¬ Correct G₀ X Y out)).mpr hpos1
    linarith
  have hG0_under_K1 : evalRand π (memNoise K₁) (Correct G₀ X Y) = 1 := by
    linarith [evalRand_add_compl π (memNoise K₁) (Correct G₀ X Y)]
  -- Yet `Correct G₁ ⊆ ¬ Correct G₀`, contradiction!
  have hle_compl : evalRand π (memNoise K₁) (Correct G₁ X Y) ≤
      evalRand π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out) := by
    apply evalRand_mono
    intro out hc1 hc0
    rcases hc0 with ⟨_, S, _, hout⟩ | ⟨hnA, _⟩
    · rcases hc1 with ⟨hA1, _⟩ | ⟨_, hnone⟩
      · exact unadjChainDAG_not_adjustable X Y hXY hA1
      · rw [hout] at hnone; cases hnone
    · exact hnA ⟨∅, (chainDAG_valid_iff X Y ∅).mpr rfl⟩
  linarith

/-! ### Lemma L5.3 & Lemma L5.4: Adaptive TV Tree Bound & Disjoint-Hits Budget Conservation -/

lemma adaptive_tv_tree_bound {Q Ans Out : Type*} [Fintype Ans]
    (K₀ K₁ : Q → PMF_fin Ans) (S_hit : Q → Prop) {c : ℝ} (_hc : 0 ≤ c)
    (hstep : ∀ q, tv (K₀ q) (K₁ q) ≤ (if S_hit q then (1 : ℝ) else 0) * c)
    (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, |evalProbAt hist P (memNoise K₀) E - evalProbAt hist P (memNoise K₁) E| ≤
      c * expHits S_hit K₀ P := by
  induction P with
  | halt out =>
    intro hist; simp [evalProbAt, expHits]
  | ask q cont ih =>
    intro hist
    unfold evalProbAt expHits
    rw [show memNoise K₀ hist q = K₀ q from rfl, show memNoise K₁ hist q = K₁ q from rfl]
    set f₀ : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₀) E
    set f₁ : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₁) E
    have hdecomp :
        (∑ a : Ans, (K₀ q).prob a * f₀ a) - (∑ a : Ans, (K₁ q).prob a * f₁ a) =
        (∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)) +
        (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)) := by
      have hzero : ∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (1 / 2) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, (K₀ q).sum_eq_one, (K₁ q).sum_eq_one]
        ring
      have hsum1 : (∑ a : Ans, (K₀ q).prob a * f₀ a) - (∑ a : Ans, (K₁ q).prob a * f₁ a) =
          (∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)) +
          (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * f₁ a) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      have hsum2 : ∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2) =
          (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * f₁ a) -
          (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (1 / 2)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      linarith
    have hpart1 : |∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)| ≤
        c * ∑ a : Ans, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by
      calc |∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)|
          ≤ ∑ a : Ans, |(K₀ q).prob a * (f₀ a - f₁ a)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Ans, (K₀ q).prob a * |f₀ a - f₁ a| := by
            apply Finset.sum_congr rfl; intro a _
            rw [abs_mul, abs_of_nonneg ((K₀ q).nonneg a)]
        _ ≤ ∑ a : Ans, (K₀ q).prob a * (c * expHits S_hit K₀ (cont a)) :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((K₀ q).nonneg a))
        _ = c * ∑ a : Ans, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
    have hpart2 : |∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)| ≤
        (if S_hit q then (1 : ℝ) else 0) * c := by
      calc |∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)|
          ≤ ∑ a : Ans, |((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Ans, |(K₀ q).prob a - (K₁ q).prob a| * |f₁ a - 1 / 2| := by
            apply Finset.sum_congr rfl; intro a _; rw [abs_mul]
        _ ≤ ∑ a : Ans, |(K₀ q).prob a - (K₁ q).prob a| * (1 / 2) := by
            apply Finset.sum_le_sum; intro a _
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_le]
            have h0 := evalProbAt_nonneg ((q, a) :: hist) (cont a) (memNoise K₁) E
            have h1 := evalProbAt_le_one ((q, a) :: hist) (cont a) (memNoise K₁) E
            constructor <;> linarith
        _ = tv (K₀ q) (K₁ q) := by unfold tv; rw [← Finset.sum_mul, mul_comm]
        _ ≤ (if S_hit q then (1 : ℝ) else 0) * c := hstep q
    rw [hdecomp]
    calc |(∑ a, (K₀ q).prob a * (f₀ a - f₁ a)) + (∑ a, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2))|
        ≤ |∑ a, (K₀ q).prob a * (f₀ a - f₁ a)| + |∑ a, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)| :=
          abs_add_le _ _
      _ ≤ c * (∑ a, (K₀ q).prob a * expHits S_hit K₀ (cont a)) + (if S_hit q then (1 : ℝ) else 0) * c := by
          linarith
      _ = c * ((if S_hit q then (1 : ℝ) else 0) + ∑ a, (K₀ q).prob a * expHits S_hit K₀ (cont a)) := by ring

lemma adaptive_tv_rand_bound {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (K₀ K₁ : Q → PMF_fin Ans) (S_hit : Q → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ q, tv (K₀ q) (K₁ q) ≤ (if S_hit q then (1 : ℝ) else 0) * c)
    (π : RandProtocol Q Ans Out B) (E : Out → Prop) :
    |evalRand π (memNoise K₀) E - evalRand π (memNoise K₁) E| ≤
      c * expHitsRand S_hit K₀ π := by
  unfold evalRand evalProb expHitsRand
  rw [← Finset.sum_sub_distrib]
  calc |∑ i : Fin π.numCoins, (π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₀) E -
          π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₁) E)|
      ≤ ∑ i : Fin π.numCoins, |π.weights.prob i * (evalProbAt [] (π.tree i) (memNoise K₀) E -
          evalProbAt [] (π.tree i) (memNoise K₁) E)| := by
        calc _ ≤ ∑ i, |π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₀) E -
                π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₁) E| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := Finset.sum_congr rfl (fun i _ => by rw [← mul_sub])
    _ = ∑ i : Fin π.numCoins, π.weights.prob i *
          |evalProbAt [] (π.tree i) (memNoise K₀) E - evalProbAt [] (π.tree i) (memNoise K₁) E| := by
        apply Finset.sum_congr rfl; intro i _; rw [abs_mul, abs_of_nonneg (π.weights.nonneg i)]
    _ ≤ ∑ i : Fin π.numCoins, π.weights.prob i * (c * expHits S_hit K₀ (π.tree i)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (adaptive_tv_tree_bound K₀ K₁ S_hit hc hstep (π.tree i) E []) (π.weights.nonneg i))
    _ = c * ∑ i : Fin π.numCoins, π.weights.prob i * expHits S_hit K₀ (π.tree i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Lemma L5.4: Pairwise-disjoint expected query hits sum to at most the query budget `B`. -/
lemma disjoint_hits_sum_le_budget {I Q Ans Out : Type*} [Fintype I] [Fintype Ans]
    (S_e : I → Q → Prop)
    (hdisj : ∀ q (i j : I), i ≠ j → ¬ (S_e i q ∧ S_e j q))
    (K₀ : Q → PMF_fin Ans) :
    ∀ {B : ℕ} (P : DetProtocol Q Ans Out), P.UsesAtMost B →
      ∑ i : I, expHits (S_e i) K₀ P ≤ (B : ℝ) := by
  intro B P
  induction P generalizing B with
  | halt out =>
    intro _; simp [expHits]
  | ask q cont ih =>
    intro hB
    cases B with
    | zero => exact False.elim hB
    | succ b =>
      unfold expHits
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hhit_le1 : ∑ i : I, (if S_e i q then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hex : ∃ i₀ : I, S_e i₀ q
        · rcases hex with ⟨i₀, hi₀⟩
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hne
            have hnj : ¬ S_e j q := fun hj => hdisj q j i₀ hne ⟨hj, hi₀⟩
            simp [hnj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push_neg at hex
          have h0 : ∑ i : I, (if S_e i q then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun i _ => by simp [hex i])
          linarith
      have hcont_le : ∑ a : Ans, ∑ i : I, (K₀ q).prob a * expHits (S_e i) K₀ (cont a) ≤ (b : ℝ) := by
        calc ∑ a : Ans, ∑ i : I, (K₀ q).prob a * expHits (S_e i) K₀ (cont a)
            = ∑ a : Ans, (K₀ q).prob a * ∑ i : I, expHits (S_e i) K₀ (cont a) := by
              apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
          _ ≤ ∑ a : Ans, (K₀ q).prob a * (b : ℝ) :=
              Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ih a (hB a)) ((K₀ q).nonneg a))
          _ = (b : ℝ) := by rw [← Finset.sum_mul, (K₀ q).sum_eq_one, one_mul]
      push_cast
      linarith

lemma disjoint_hits_rand_sum_le_budget {I Q Ans Out : Type*} [Fintype I] [Fintype Ans] {B : ℕ}
    (S_e : I → Q → Prop)
    (hdisj : ∀ q (i j : I), i ≠ j → ¬ (S_e i q ∧ S_e j q))
    (K₀ : Q → PMF_fin Ans) (π : RandProtocol Q Ans Out B) :
    ∑ i : I, expHitsRand (S_e i) K₀ π ≤ (B : ℝ) := by
  unfold expHitsRand
  rw [Finset.sum_comm]
  calc ∑ j : Fin π.numCoins, ∑ i : I, π.weights.prob j * expHits (S_e i) K₀ (π.tree j)
      = ∑ j : Fin π.numCoins, π.weights.prob j * ∑ i : I, expHits (S_e i) K₀ (π.tree j) := by
        apply Finset.sum_congr rfl; intro j _; rw [← Finset.mul_sum]
    _ ≤ ∑ j : Fin π.numCoins, π.weights.prob j * (B : ℝ) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (disjoint_hits_sum_le_budget S_e hdisj K₀ (π.tree j) (π.hBudget j)) (π.weights.nonneg j))
    _ = (B : ℝ) := by rw [← Finset.sum_mul, π.weights.sum_eq_one, one_mul]

/-! ### Unified Bridge-Family Lower Bound Engine & Small/Bipartite-Star Families (L5.5 & Thm B3) -/

private lemma extractPrimary_family_singleton {n : ℕ} (S : Finset (Fin n)) :
    extractPrimary .familySet ({S} : Finset (Finset (Fin n))) = some S := by
  dsimp only [extractPrimary]
  have hne : ({S} : Finset (Finset (Fin n))).Nonempty := Finset.singleton_nonempty S
  rw [dif_pos hne]
  congr 1
  exact Finset.mem_singleton.mp hne.choose_spec

private lemma extractPrimary_family_empty {n : ℕ} :
    extractPrimary .familySet (∅ : Finset (Finset (Fin n))) = none := by
  dsimp only [extractPrimary]
  rw [dif_neg Finset.not_nonempty_empty]

/-- Generic adaptive TV + KL lower-bound engine for any zero-leakage bridge family `{H_e}_{e ∈ I}`
over a base graph `H₀`. -/
private theorem bridge_family_lower_bound (mode : OracleMode) {n m₀ m₁ : ℕ}
    {X Y : Fin n}
    {I : Type*} [Fintype I] (ep : I → Pair n) (hep : Function.Injective ep)
    (H₀ : CausalDAG n m₀) (hnoYX₀ : ¬ Reaches H₀.edge (Sum.inl Y) (Sum.inl X))
    (H : I → CausalDAG n m₁) (hnoYX : ∀ i, ¬ Reaches (H i).edge (Sum.inl Y) (Sum.inl X))
    (hA₀ : ∃ S, IsValidAdjSet H₀ X Y S) (hA₁ : ∀ i, ¬ ∃ S, IsValidAdjSet (H i) X Y S)
    (hdiff : ∀ i q, q.pair = ep i →
      MinPrimarySets H₀ X Y q = {∅} ∧ MinPrimarySets (H i) X Y q = ∅)
    (hsame : ∀ i q, q.pair ≠ ep i →
      MinPrimarySets (H i) X Y q = MinPrimarySets H₀ X Y q)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (_hη0 : 0 ≤ η) (hη1 : η < 1 / 2) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    ((Fintype.card I : ℝ) * (1 - 2 * η) ≤ (1 - 2 * ε) * (B : ℝ)) ∧
    (0 < ε → 0 < η → (Fintype.card I : ℝ) * dKL η ≤ dKL ε * (B : ℝ)) := by
  rcases hach with ⟨π, hπ⟩
  let O₀ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets H₀ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets H₀ X Y q)
  let O_i : I → Query n → Answer n mode := fun i q =>
    match mode with
    | .familySet => MinPrimarySets (H i) X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets (H i) X Y q)
  have hO₀ : IsValidOracle mode H₀ X Y O₀ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet H₀ X Y (fun _ => rfl) q
    · rfl
  have hO_i : ∀ i, IsValidOracle mode (H i) X Y (O_i i) := by
    intro i; cases mode <;> intro q
    · exact extractPrimary_valid .familySet (H i) X Y (fun _ => rfl) q
    · rfl
  let a_blk : Answer n mode := match mode with | .familySet => {∅} | .singleSet => some ∅
  let a_unb : Answer n mode := match mode with | .familySet => ∅ | .singleSet => none
  have hne_ab : a_blk ≠ a_unb := by
    cases mode <;> simp [a_blk, a_unb]
  have hO₀_hit : ∀ i q, q.pair = ep i → O₀ q = a_blk := by
    intro i q hq
    have hd := (hdiff i q hq).1
    cases mode with
    | familySet => exact hd
    | singleSet => dsimp [O₀, a_blk]; rw [hd, extractPrimary_family_singleton]
  have hOi_hit : ∀ i q, q.pair = ep i → O_i i q = a_unb := by
    intro i q hq
    have hd := (hdiff i q hq).2
    cases mode with
    | familySet => exact hd
    | singleSet => dsimp [O_i, a_unb]; rw [hd, extractPrimary_family_empty]
  have hOi_miss : ∀ i q, q.pair ≠ ep i → O_i i q = O₀ q := by
    intro i q hq
    have hs := hsame i q hq
    cases mode with
    | familySet => exact hs
    | singleSet => dsimp [O_i, O₀]; rw [hs]
  -- Shared base channel `K₀` and per-bridge swapped channel `K_e i`
  let K₀ : Query n → PMF_fin (Answer n mode) := fun q =>
    if ∃ i : I, q.pair = ep i then
      PMF_fin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)
    else PMF_fin.dirac (O₀ q)
  let K_e : I → Query n → PMF_fin (Answer n mode) := fun i q =>
    if q.pair = ep i then
      PMF_fin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)
    else K₀ q
  have hN₀ : ObeysModel1 O₀ ε (memNoise K₀) := by
    intro hist q; dsimp [memNoise, K₀]
    by_cases hhit : ∃ i : I, q.pair = ep i
    · rw [if_pos hhit]
      rcases hhit with ⟨i, hi⟩
      rw [hO₀_hit i q hi]
      simp [PMF_fin.twoPoint]
    · rw [if_neg hhit]; simp [PMF_fin.dirac, hε0]
  have hNe : ∀ i, ObeysModel1 (O_i i) ε (memNoise (K_e i)) := by
    intro i hist q; dsimp [memNoise, K_e]
    by_cases hhit : q.pair = ep i
    · rw [if_pos hhit, hOi_hit i q hhit]
      simp [PMF_fin.twoPoint, hne_ab.symm]
    · rw [if_neg hhit, hOi_miss i q hhit]
      exact hN₀ hist q
  -- Protocol performance on `H₀` vs `H i`
  let E₀ : Output n → Prop := Correct H₀ X Y
  have hp₀_ge : 1 - η ≤ evalRand π (memNoise K₀) E₀ :=
    hπ m₀ H₀ hnoYX₀ O₀ hO₀ (memNoise K₀) hN₀
  have hqi_le : ∀ i, evalRand π (memNoise (K_e i)) E₀ ≤ η := by
    intro i
    have hwin_i : 1 - η ≤ evalRand π (memNoise (K_e i)) (Correct (H i) X Y) :=
      hπ m₁ (H i) (hnoYX i) (O_i i) (hO_i i) (memNoise (K_e i)) (hNe i)
    have hle_compl : evalRand π (memNoise (K_e i)) (Correct (H i) X Y) ≤
        evalRand π (memNoise (K_e i)) (fun out => ¬ E₀ out) := by
      apply evalRand_mono
      intro out hci hc0
      rcases hc0 with ⟨_, S, _, hout⟩ | ⟨hnA, _⟩
      · rcases hci with ⟨hA, _⟩ | ⟨_, hnone⟩
        · exact hA₁ i hA
        · rw [hout] at hnone; cases hnone
      · exact hnA hA₀
    linarith [evalRand_add_compl π (memNoise (K_e i)) E₀]
  let S_e : I → Query n → Prop := fun i q => q.pair = ep i
  have hS_disj : ∀ q (i j : I), i ≠ j → ¬ (S_e i q ∧ S_e j q) := by
    intro q i j hne ⟨hi, hj⟩
    exact hne (hep (hi.symm.trans hj))
  have hbudget : ∑ i : I, expHitsRand (S_e i) K₀ π ≤ (B : ℝ) :=
    disjoint_hits_rand_sum_le_budget S_e hS_disj K₀ π
  constructor
  · -- Part 1: TV bound
    have htv_step : ∀ i q, tv (K₀ q) (K_e i q) ≤ (if S_e i q then (1 : ℝ) else 0) * (1 - 2 * ε) := by
      intro i q
      by_cases hq : q.pair = ep i
      · simp only [S_e, hq, ite_true, one_mul]
        have hex : ∃ j : I, q.pair = ep j := ⟨i, hq⟩
        dsimp [tv, K₀, K_e]
        rw [if_pos hex, if_pos hq]
        have hsum : ∑ a : Answer n mode,
            |(PMF_fin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a -
             (PMF_fin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)).prob a| =
            2 * (1 - 2 * ε) := by
          have hsupp : ∀ a : Answer n mode, a ∉ ({a_blk, a_unb} : Finset (Answer n mode)) →
              |(PMF_fin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a -
               (PMF_fin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)).prob a| = 0 := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
            simp [PMF_fin.twoPoint, ha.1, ha.2]
          rw [← Finset.sum_subset (Finset.subset_univ ({a_blk, a_unb} : Finset _)) (fun a _ ha => hsupp a ha)]
          rw [Finset.sum_pair hne_ab]
          simp only [PMF_fin.twoPoint, ite_true, if_neg hne_ab.symm]
          have hpos : 0 ≤ 1 - 2 * ε := by linarith
          rw [show 1 - ε - ε = 1 - 2 * ε by ring, show 1 - (1 - ε) - (1 - ε) = -(1 - 2 * ε) by ring,
              abs_neg, abs_of_nonneg hpos]
          ring
        rw [hsum]; linarith
      · simp only [S_e, hq, ite_false, zero_mul]
        dsimp [tv, K_e]
        rw [if_neg hq]
        simp
    have hper_i : ∀ i : I, 1 - 2 * η ≤ (1 - 2 * ε) * expHitsRand (S_e i) K₀ π := by
      intro i
      have htv := adaptive_tv_rand_bound K₀ (K_e i) (S_e i) (c := 1 - 2 * ε) (by linarith)
        (fun q => by convert htv_step i q) π E₀
      have hdiff_le : evalRand π (memNoise K₀) E₀ - evalRand π (memNoise (K_e i)) E₀ ≤
          |evalRand π (memNoise K₀) E₀ - evalRand π (memNoise (K_e i)) E₀| := le_abs_self _
      linarith [hqi_le i]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have h12ε : 0 ≤ 1 - 2 * ε := by linarith
    calc (Fintype.card I : ℝ) * (1 - 2 * η)
        ≤ (1 - 2 * ε) * ∑ i : I, expHitsRand (S_e i) K₀ π := hsum
      _ ≤ (1 - 2 * ε) * (B : ℝ) := mul_le_mul_of_nonneg_left hbudget h12ε
  · -- Part 2: KL bound (`0 < ε`, `0 < η`)
    intro hε_pos hη_pos
    have hsym : ∀ i q a, 0 < (K₀ q).prob a ↔ 0 < (K_e i q).prob a := by
      intro i q a
      dsimp [K_e]
      by_cases hq : q.pair = ep i
      · rw [if_pos hq]
        dsimp [K₀]
        rw [if_pos ⟨i, hq⟩]
        dsimp [PMF_fin.twoPoint]
        by_cases ha1 : a = a_blk
        · rw [if_pos ha1, if_pos ha1]; constructor <;> intro _ <;> linarith
        · rw [if_neg ha1, if_neg ha1]
          by_cases ha2 : a = a_unb
          · rw [if_pos ha2, if_pos ha2]; constructor <;> intro _ <;> linarith
          · rw [if_neg ha2, if_neg ha2]
      · rw [if_neg hq]
    have hkl_step : ∀ i q, ∑ a : Answer n mode, (K₀ q).prob a * rlog ((K₀ q).prob a / (K_e i q).prob a) ≤
        (if S_e i q then (1 : ℝ) else 0) * dKL ε := by
      intro i q
      by_cases hq : q.pair = ep i
      · simp only [S_e, hq, ite_true, one_mul]
        dsimp [K₀, K_e]
        rw [if_pos ⟨i, hq⟩, if_pos hq]
        have hsupp : ∀ a : Answer n mode, a ∉ ({a_blk, a_unb} : Finset (Answer n mode)) →
            (PMF_fin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a *
              rlog ((PMF_fin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a /
                (PMF_fin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)).prob a) = 0 := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          simp [PMF_fin.twoPoint, ha.1, ha.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({a_blk, a_unb} : Finset _)) (fun a _ ha => hsupp a ha)]
        rw [Finset.sum_pair hne_ab]
        simp only [PMF_fin.twoPoint, ite_true, if_neg hne_ab.symm]
        have h1e : 1 - (1 - ε) = ε := by ring
        rw [h1e]
        have hkl_eq := kl0_symm_eq_dKL hε_pos (by linarith : ε < 1)
        unfold kl0 at hkl_eq
        rw [h1e] at hkl_eq
        linarith
      · simp only [S_e, hq, ite_false, zero_mul]
        dsimp [K_e]
        rw [if_neg hq]
        have hzero : ∑ a : Answer n mode, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₀ q).prob a) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          by_cases h0 : (K₀ q).prob a = 0
          · rw [h0, zero_mul]
          · rw [div_self h0, rlog_one, mul_zero]
        linarith
    have hper_i : ∀ i : I, dKL η ≤ dKL ε * expHitsRand (S_e i) K₀ π := by
      intro i
      have hp0_pos : 0 < evalRand π (memNoise K₀) E₀ := by linarith
      have hqi_pos : 0 < evalRand π (memNoise (K_e i)) E₀ :=
        (same_support_evalRand K₀ (K_e i) (hsym i) π E₀).mp hp0_pos
      have hqi_compl_pos : 0 < evalRand π (memNoise (K_e i)) (fun out => ¬ E₀ out) := by
        linarith [hqi_le i, evalRand_add_compl π (memNoise (K_e i)) E₀]
      have hp0_compl_pos : 0 < evalRand π (memNoise K₀) (fun out => ¬ E₀ out) :=
        (same_support_evalRand K₀ (K_e i) (hsym i) π (fun out => ¬ E₀ out)).mpr hqi_compl_pos
      have hp0_lt1 : evalRand π (memNoise K₀) E₀ < 1 := by
        linarith [evalRand_add_compl π (memNoise K₀) E₀]
      have hmono := kl0_mono_bregman hqi_pos (hqi_le i) hη1 hp₀_ge hp0_lt1
      have hkl := adaptive_kl_rand_bound K₀ (K_e i) (hsym i) (S_e i) (D := dKL ε)
        (le_of_lt (dKL_pos hε_pos hε1)) (fun q => by convert hkl_step i q) π E₀
      exact le_trans hmono hkl
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    calc (Fintype.card I : ℝ) * dKL η
        ≤ dKL ε * ∑ i : I, expHitsRand (S_e i) K₀ π := hsum
      _ ≤ dKL ε * (B : ℝ) := mul_le_mul_of_nonneg_left hbudget (le_of_lt (dKL_pos hε_pos hε1))

/-! ### Small Bridge Pair (`n ≥ 2`, `M = 1`): `smallBaseDAG` vs `smallUnadjDAG` -/

section SmallBridgePair

variable {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y)

def smallBaseDAG : CausalDAG n 0 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => u = X ∧ v = Y
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v => if v = X then 1 else if v = Y then 2 else 0
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr i => exact Fin.elim0 i
      | inl v =>
        rcases hab with ⟨rfl, rfl⟩
        simp [hXY.symm]

def smallUnadjDAG : CausalDAG n 1 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => u = X ∧ v = Y
    | Sum.inr _, Sum.inl v => v = X ∨ v = Y
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = X then 1 else if v = Y then 2 else 0
  acyclic := by
    intro a b hab
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with rfl | rfl <;> simp [hXY.symm]
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩; simp [hXY.symm]

def pairXY : Pair n :=
  if h : X < Y then ⟨X, Y, h⟩ else ⟨Y, X, lt_of_le_of_ne (not_lt.mp h) hXY.symm⟩

lemma pairXY_eq_iff (p : Pair n) :
    p = pairXY hXY ↔ (p.fst = X ∧ p.snd = Y) ∨ (p.fst = Y ∧ p.snd = X) := by
  constructor
  · rintro rfl
    dsimp [pairXY]; split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    cases p with | mk a b hab =>
    dsimp only at h
    dsimp only [pairXY]
    split_ifs with hlt
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (not_lt.mpr (le_of_lt hlt))
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hab hlt
      · rfl

lemma smallBaseDAG_no_Y_to_X : ¬ Reaches (smallBaseDAG hXY).edge (Sum.inl Y) (Sum.inl X) := by
  intro h; have hle := reaches_topo_le (smallBaseDAG hXY).acyclic h; simp [smallBaseDAG, hXY.symm] at hle

lemma smallUnadjDAG_no_Y_to_X : ¬ Reaches (smallUnadjDAG hXY).edge (Sum.inl Y) (Sum.inl X) := by
  intro h; have hle := reaches_topo_le (smallUnadjDAG hXY).acyclic h; simp [smallUnadjDAG, hXY.symm] at hle

lemma smallBaseDAG_valid_empty : IsValidAdjSet (smallBaseDAG hXY) X Y ∅ := by
  refine ⟨by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
  intro w _ _
  cases w with
  | nil => exact hXY rfl
  | @cons _ mid _ h1 _ =>
    rcases h1 with ⟨he, hnot⟩ | ⟨he, hnot⟩
    · cases mid with
      | inr i => exact Fin.elim0 i
      | inl mv =>
        rcases he with ⟨_, rfl⟩
        exact hnot ⟨rfl, ⟨fun h => hXY (Sum.inl.inj h).symm,
          Relation.ReflTransGen.single ⟨rfl, rfl⟩, Relation.ReflTransGen.refl⟩⟩
    · cases mid with
      | inr i => exact Fin.elim0 i
      | inl mv => exact hXY he.2

lemma smallUnadjDAG_not_adjustable : ¬ ∃ S, IsValidAdjSet (smallUnadjDAG hXY) X Y S := by
  rintro ⟨S, hS⟩
  have he1 : pbdRel (smallUnadjDAG hXY) X Y (Sum.inr 0) (Sum.inl X) :=
    ⟨Or.inl rfl, fun h => by cases h.1⟩
  have he2 : pbdRel (smallUnadjDAG hXY) X Y (Sum.inr 0) (Sum.inl Y) :=
    ⟨Or.inr rfl, fun h => by cases h.1⟩
  let w : DAGWalk (pbdRel (smallUnadjDAG hXY) X Y) (Sum.inl X) (Sum.inl Y) :=
    .cons (Or.inr he1) (.cons (Or.inl he2) .nil)
  have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY]
  have hopen : IsAncOpen (pbdRel (smallUnadjDAG hXY) X Y) (obsSet S) w := by
    dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
    have hnc : ¬ (pbdRel (smallUnadjDAG hXY) X Y (Sum.inl X) (Sum.inr 0) ∧
        pbdRel (smallUnadjDAG hXY) X Y (Sum.inl Y) (Sum.inr 0)) :=
      fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
    rw [if_neg hnc]; exact ⟨inr_not_mem_obsSet, trivial⟩
  exact hS.2.2.2 w hsimp hopen

lemma smallBaseDAG_minPrimarySets (q : Query n) :
    MinPrimarySets (smallBaseDAG hXY) X Y q = {∅} := by
  have hnoarc : ∀ {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      ¬ HasConfoundingArc (smallBaseDAG hXY) P Q T := by
    intro P Q hPQ T harc
    rcases confoundingArc_exists_branch_peak (smallBaseDAG hXY) hPQ harc with
      ⟨c, a₁, b₁, _, hca, hcb, hab₁, _, _⟩
    cases c with
    | inr i => exact Fin.elim0 i
    | inl cv =>
      cases a₁ with
      | inr i => exact Fin.elim0 i
      | inl va =>
        cases b₁ with
        | inr i => exact Fin.elim0 i
        | inl vb =>
          rcases hca with ⟨_, rfl⟩
          rcases hcb with ⟨_, rfl⟩
          exact hab₁ rfl
  ext C
  rw [mem_minPrimarySets, Finset.mem_singleton]
  have h0adm : IsAdmissibleBlocker (smallBaseDAG hXY) X Y q ∅ :=
    ⟨Finset.disjoint_empty_left _, hnoarc (ne_of_lt q.pair.hlt) _⟩
  constructor
  · rintro ⟨_, hmin⟩
    by_contra hne
    exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0adm
  · rintro rfl
    exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩

lemma smallUnadjDAG_minPrimarySets (q : Query n) :
    (q.pair = pairXY hXY → MinPrimarySets (smallUnadjDAG hXY) X Y q = ∅) ∧
    (q.pair ≠ pairXY hXY → MinPrimarySets (smallUnadjDAG hXY) X Y q = {∅}) := by
  have harc_iff : ∀ {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      HasConfoundingArc (smallUnadjDAG hXY) P Q T ↔ (P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X) := by
    intro P Q hPQ T
    have hstep : ∀ {u t : Fin n} {Obs : Set (Fin n ⊕ Fin 1)},
        DirPathAvoid (smallUnadjDAG hXY).edge Obs (Sum.inl u) (Sum.inl t) → u = X ∧ t = Y := by
      intro u t Obs ⟨w, hlw, hfw, _, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl m₁ =>
          rcases hfw.1 with ⟨huX, hmY⟩
          subst m₁
          cases rest with
          | nil => exact ⟨huX, rfl⟩
          | @cons _ m₂ _ _ _ =>
            cases m₂ with
            | inr _ => exact False.elim hfw.2.1
            | inl _ => exact absurd hfw.2.1.1 hXY.symm
    constructor
    · intro harc
      rcases confoundingArc_exists_branch_peak (smallUnadjDAG hXY) hPQ harc with
        ⟨c, a₁, b₁, _, hca, hcb, hab₁, ha_path, hb_path⟩
      cases c with
      | inl cv =>
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        rcases hca with ⟨_, rfl⟩; rcases hcb with ⟨_, rfl⟩; exact absurd rfl hab₁
      | inr lu =>
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        have hva : va = X ∨ va = Y := hca
        have hvb : vb = X ∨ vb = Y := hcb
        rcases hva with hva | hva <;> rcases hvb with hvb | hvb
        · subst va; subst vb; exact absurd rfl hab₁
        · subst va; subst vb
          have hQY : Q = Y := by
            rcases hb_path with h | hdp
            · exact (Sum.inl.inj h).symm
            · exact absurd (hstep hdp).1 hXY.symm
          rcases ha_path with h | hdp
          · exact Or.inl ⟨(Sum.inl.inj h).symm, hQY⟩
          · exact absurd ((hstep hdp).2.trans hQY.symm) hPQ
        · subst va; subst vb
          have hPY : P = Y := by
            rcases ha_path with h | hdp
            · exact (Sum.inl.inj h).symm
            · exact absurd (hstep hdp).1 hXY.symm
          rcases hb_path with h | hdp
          · exact Or.inr ⟨hPY, (Sum.inl.inj h).symm⟩
          · exact absurd (hPY.trans (hstep hdp).2.symm) hPQ
        · subst va; subst vb; exact absurd rfl hab₁
    · rintro (⟨hP, hQ⟩ | ⟨hP, hQ⟩)
      · subst P; subst Q
        have he1 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl X) := Or.inl rfl
        have he2 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl Y) := Or.inr rfl
        exact ⟨Sum.inr 0,
          ⟨.cons (Or.inl he1) .nil, Nat.succ_pos 0, ⟨he1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl he2) .nil, Nat.succ_pos 0, ⟨he2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
      · subst P; subst Q
        have he1 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl Y) := Or.inr rfl
        have he2 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl X) := Or.inl rfl
        exact ⟨Sum.inr 0,
          ⟨.cons (Or.inl he1) .nil, Nat.succ_pos 0, ⟨he1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl he2) .nil, Nat.succ_pos 0, ⟨he2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  constructor
  · intro hpair
    apply Finset.eq_empty_of_forall_notMem
    intro C hC
    apply ((mem_minPrimarySets _ X Y).mp hC).1.2
    rw [harc_iff (ne_of_lt q.pair.hlt)]
    exact (pairXY_eq_iff hXY q.pair).mp hpair
  · intro hne
    have hnoarc : ∀ T, ¬ HasConfoundingArc (smallUnadjDAG hXY) q.pair.fst q.pair.snd T := by
      intro T harc
      exact hne ((pairXY_eq_iff hXY q.pair).mpr ((harc_iff (ne_of_lt q.pair.hlt) T).mp harc))
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    have h0adm : IsAdmissibleBlocker (smallUnadjDAG hXY) X Y q ∅ :=
      ⟨Finset.disjoint_empty_left _, hnoarc _⟩
    constructor
    · rintro ⟨_, hmin⟩
      by_contra hCne
      exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hCne⟩) h0adm
    · rintro rfl
      exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩

end SmallBridgePair

/-! ### Lemma L5.5: Bipartite-Star Bridge Family (`n ≥ 4`, `M(n) = ⌊(n-2)²/4⌋`) -/

section BipartiteStarBridge

def bridgeP (n : ℕ) : ℕ := (n - 2) / 2
def bridgeQ (n : ℕ) : ℕ := (n - 2) - (n - 2) / 2

lemma bridgeP_add_bridgeQ (n : ℕ) : bridgeP n + bridgeQ n = n - 2 := by
  unfold bridgeP bridgeQ; omega

lemma bridgeP_mul_bridgeQ (n : ℕ) : bridgeP n * bridgeQ n = (n - 2) ^ 2 / 4 := by
  unfold bridgeP bridgeQ
  set d := n - 2
  set p := d / 2
  set q := d - p
  have hmod : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
  rcases hmod with h0 | h1
  · have hd : d = 2 * p := by omega
    have hq : q = p := by omega
    have hsq : d ^ 2 = 4 * (p * q) := by rw [hd, hq]; ring
    omega
  · have hd : d = 2 * p + 1 := by omega
    have hq : q = p + 1 := by omega
    have hsq : d ^ 2 = 4 * (p * q) + 1 := by rw [hd, hq]; ring
    omega

variable {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y)

noncomputable def bridgeA (i : Fin (bridgeP n)) : Fin n :=
  (otherEquiv hXY ⟨i.val, by have := bridgeP_add_bridgeQ n; omega⟩).1

noncomputable def bridgeB (j : Fin (bridgeQ n)) : Fin n :=
  (otherEquiv hXY ⟨bridgeP n + j.val, by have := bridgeP_add_bridgeQ n; omega⟩).1

lemma bridgeA_ne_X (i : Fin (bridgeP n)) : bridgeA hXY i ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).1
lemma bridgeA_ne_Y (i : Fin (bridgeP n)) : bridgeA hXY i ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).2
lemma bridgeB_ne_X (j : Fin (bridgeQ n)) : bridgeB hXY j ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).1
lemma bridgeB_ne_Y (j : Fin (bridgeQ n)) : bridgeB hXY j ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).2).2

lemma bridgeA_inj : Function.Injective (bridgeA hXY) := by
  intro i₁ i₂ h
  have heq := (otherEquiv hXY).injective (Subtype.ext h)
  exact Fin.ext (by simpa using congrArg Fin.val heq)

lemma bridgeB_inj : Function.Injective (bridgeB hXY) := by
  intro j₁ j₂ h
  have heq := (otherEquiv hXY).injective (Subtype.ext h)
  have hv := congrArg Fin.val heq
  dsimp at hv
  exact Fin.ext (by omega)

lemma bridgeA_ne_B (i : Fin (bridgeP n)) (j : Fin (bridgeQ n)) :
    bridgeA hXY i ≠ bridgeB hXY j := by
  intro h
  have heq := (otherEquiv hXY).injective (Subtype.ext h)
  have hv := congrArg Fin.val heq
  dsimp at hv
  omega

lemma otherVerts_eq_bridgeA_or_bridgeB {v : Fin n} (hv : v ∈ otherVerts X Y) :
    (∃ i : Fin (bridgeP n), v = bridgeA hXY i) ∨ (∃ j : Fin (bridgeQ n), v = bridgeB hXY j) := by
  set idx := (otherEquiv hXY).symm ⟨v, hv⟩
  have hval : (otherEquiv hXY idx).1 = v := congrArg Subtype.val ((otherEquiv hXY).apply_symm_apply ⟨v, hv⟩)
  by_cases hlt : idx.val < bridgeP n
  · refine Or.inl ⟨⟨idx.val, hlt⟩, ?_⟩
    unfold bridgeA
    rw [← hval]
  · refine Or.inr ⟨⟨idx.val - bridgeP n, by have := bridgeP_add_bridgeQ n; omega⟩, ?_⟩
    unfold bridgeB
    symm
    trans (otherEquiv hXY idx).1
    · congr 1; apply congrArg (otherEquiv hXY); apply Fin.ext; dsimp; omega
    · exact hval

def bridgeUX (i : Fin (bridgeP n)) : Fin (bridgeP n + bridgeQ n + 1) :=
  ⟨i.val, by omega⟩
def bridgeUY (j : Fin (bridgeQ n)) : Fin (bridgeP n + bridgeQ n + 1) :=
  ⟨bridgeP n + j.val, by omega⟩
def bridgeUbr (n : ℕ) : Fin (bridgeP n + bridgeQ n + 1) :=
  ⟨bridgeP n + bridgeQ n, by omega⟩

/-- Unified bipartite-star DAG family: `opt = none` is base `H₀`; `opt = some (i₀, j₀)` adds bridge `U_br → A_{i₀}, B_{j₀}`. -/
noncomputable def bridgeDAG (opt : Option (Fin (bridgeP n) × Fin (bridgeQ n))) :
    CausalDAG n (bridgeP n + bridgeQ n + 1) where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (∃ i : Fin (bridgeP n), u = bridgeA hXY i ∧ v = Y) ∨
        (∃ j : Fin (bridgeQ n), u = bridgeB hXY j ∧ v = X)
    | Sum.inr lu, Sum.inl v =>
        (∃ i : Fin (bridgeP n), lu = bridgeUX i ∧ (v = X ∨ v = bridgeA hXY i)) ∨
        (∃ j : Fin (bridgeQ n), lu = bridgeUY j ∧ (v = Y ∨ v = bridgeB hXY j)) ∨
        (∃ i₀ j₀, opt = some (i₀, j₀) ∧ lu = bridgeUbr n ∧ (v = bridgeA hXY i₀ ∨ v = bridgeB hXY j₀))
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = X then 2 else if v = Y then 3 else 1
  acyclic := by
    intro a b hab
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v =>
        rcases hab with ⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl | rfl⟩ | ⟨i₀, j₀, _, _, rfl | rfl⟩ <;>
          simp [hXY.symm, bridgeA_ne_X hXY, bridgeA_ne_Y hXY, bridgeB_ne_X hXY, bridgeB_ne_Y hXY]
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ <;>
          simp [hXY.symm, bridgeA_ne_X hXY, bridgeA_ne_Y hXY, bridgeB_ne_X hXY, bridgeB_ne_Y hXY]

noncomputable def bridgePair (e : Fin (bridgeP n) × Fin (bridgeQ n)) : Pair n :=
  if h : bridgeA hXY e.1 < bridgeB hXY e.2 then
    ⟨bridgeA hXY e.1, bridgeB hXY e.2, h⟩
  else
    ⟨bridgeB hXY e.2, bridgeA hXY e.1,
      lt_of_le_of_ne (not_lt.mp h) (bridgeA_ne_B hXY e.1 e.2).symm⟩

lemma bridgePair_eq_iff (p : Pair n) (i₀ : Fin (bridgeP n)) (j₀ : Fin (bridgeQ n)) :
    p = bridgePair hXY (i₀, j₀) ↔
      (p.fst = bridgeA hXY i₀ ∧ p.snd = bridgeB hXY j₀) ∨
      (p.fst = bridgeB hXY j₀ ∧ p.snd = bridgeA hXY i₀) := by
  constructor
  · rintro rfl; dsimp [bridgePair]; split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    cases p with | mk a b hab =>
    dsimp only at h
    dsimp only [bridgePair]
    split_ifs with hlt
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (not_lt.mpr (le_of_lt hlt))
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hab hlt
      · rfl

lemma bridgePair_inj : Function.Injective (bridgePair hXY) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hiff := (bridgePair_eq_iff hXY (bridgePair hXY (i₁, j₁)) i₂ j₂).mp h
  have h1 := (bridgePair_eq_iff hXY (bridgePair hXY (i₁, j₁)) i₁ j₁).mp rfl
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hiff with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · exact Prod.ext (bridgeA_inj hXY (ha1.symm.trans ha2)) (bridgeB_inj hXY (hb1.symm.trans hb2))
  · exact absurd (ha1.symm.trans ha2) (bridgeA_ne_B hXY i₁ j₂)
  · exact absurd (ha2.symm.trans ha1) (bridgeA_ne_B hXY i₂ j₁)
  · exact Prod.ext (bridgeA_inj hXY (hb1.symm.trans hb2)) (bridgeB_inj hXY (ha1.symm.trans ha2))

lemma bridgeDAG_no_Y_to_X (opt : Option (Fin (bridgeP n) × Fin (bridgeQ n))) :
    ¬ Reaches (bridgeDAG hXY opt).edge (Sum.inl Y) (Sum.inl X) := by
  intro h; have hle := reaches_topo_le (bridgeDAG hXY opt).acyclic h; simp [bridgeDAG, hXY.symm] at hle

lemma bridgeDAG_descXY (opt : Option (Fin (bridgeP n) × Fin (bridgeQ n))) (v : Fin n) :
    v ∈ descXY (bridgeDAG hXY opt) X Y ↔ v = X ∨ v = Y := by
  rw [mem_descXY]
  constructor
  · rintro (hXv | hYv)
    · have hle := reaches_topo_le (bridgeDAG hXY opt).acyclic hXv
      by_cases hvX : v = X; · exact Or.inl hvX
      by_cases hvY : v = Y; · exact Or.inr hvY
      simp [bridgeDAG, hvX, hvY] at hle
    · have hle := reaches_topo_le (bridgeDAG hXY opt).acyclic hYv
      by_cases hvX : v = X; · exact Or.inl hvX
      by_cases hvY : v = Y; · exact Or.inr hvY
      simp [bridgeDAG, hvX, hvY, hXY.symm] at hle
  · rintro (rfl | rfl)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr Relation.ReflTransGen.refl

/-- Base graph `H₀` (`opt = none`) is adjustable via `S = otherVerts X Y` (`A ∪ B`). -/
lemma bridgeBaseDAG_valid :
    IsValidAdjSet (bridgeDAG hXY none) X Y (otherVerts X Y) := by
  have hndesc : ∀ v ∈ otherVerts X Y, v ∉ descXY (bridgeDAG hXY none) X Y := by
    intro v hv hdv
    rw [bridgeDAG_descXY] at hdv
    have ho := mem_otherVerts.mp hv
    rcases hdv with rfl | rfl <;> [exact ho.1 rfl; exact ho.2 rfl]
  rw [district_criterion _ hXY (bridgeDAG_no_Y_to_X hXY none) hndesc]
  -- Left component `{X} ∪ A` is closed under `DistrictEdge` in `D(otherVerts X Y)`!
  let isLeft : Fin n → Prop := fun v => v = X ∨ ∃ i : Fin (bridgeP n), v = bridgeA hXY i
  have hSbar_univ : insert X (insert Y (otherVerts X Y)) = Finset.univ := by
    ext v; simp only [Finset.mem_insert, mem_otherVerts, Finset.mem_univ, iff_true]
    by_cases h1 : v = X; · exact Or.inl h1
    by_cases h2 : v = Y; · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hstep_left : ∀ {u v : Fin n},
      DistrictEdge (bridgeDAG hXY none) X Y (otherVerts X Y) u v → isLeft u → isLeft v := by
    intro u v hde hu
    rcases confoundingArc_exists_branch_peak (bridgeDAG hXY none) hde.2.2.1 hde.2.2.2 with
      ⟨c, a₁, b₁, hc_av, hca, hcb, _, ha_path, hb_path⟩
    -- Notice `Obs = obsSet Finset.univ`, so `c` MUST be latent (`inr`) and `a₁ = inl u, b₁ = inl v`!
    have hObs_univ : insert u (insert v (((insert X (insert Y (otherVerts X Y))).erase u).erase v)) = Finset.univ := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase, hSbar_univ, Finset.mem_univ, and_true, iff_true]
      by_cases h1 : z = u; · exact Or.inl h1
      by_cases h2 : z = v; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h2, h1⟩)
    rw [hObs_univ] at hc_av ha_path hb_path
    cases c with
    | inl cv => exact absurd (mem_obsSet.mpr (Finset.mem_univ cv)) hc_av
    | inr lu =>
      cases a₁ with | inr _ => exact False.elim hca | inl va =>
      cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
      have hva : va = u := by
        rcases ha_path with h | hdp
        · exact Sum.inl.inj h
        · exact absurd (mem_obsSet.mpr (Finset.mem_univ va)) hdp.choose_spec.2.2.1
      have hvb : vb = v := by
        rcases hb_path with h | hdp
        · exact Sum.inl.inj h
        · exact absurd (mem_obsSet.mpr (Finset.mem_univ vb)) hdp.choose_spec.2.2.1
      subst va; subst vb
      rcases hca with ⟨i, rfl, _⟩ | ⟨j, rfl, huB⟩ | ⟨_, _, hnone, _⟩
      · rcases hcb with ⟨i', heq, hv_eq⟩ | ⟨j', heq, _⟩ | ⟨_, _, hnone, _⟩
        · have hij : i = i' := Fin.ext (by simpa [bridgeUX] using congrArg Fin.val heq)
          subst hij
          rcases hv_eq with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨i, rfl⟩
        · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUY] at this; omega
        · cases hnone
      · -- `u ∈ {Y, B_j}` contradicts `isLeft u`!
        exfalso
        rcases hu with rfl | ⟨i, rfl⟩ <;> rcases huB with h1 | h2
        · exact hXY h1
        · exact bridgeB_ne_X hXY j h2.symm
        · exact bridgeA_ne_Y hXY i h1
        · exact bridgeA_ne_B hXY i j h2
      · cases hnone
  intro hreach
  have hYleft : isLeft Y := by
    have hinv : ∀ {a b : Fin n},
        Reaches (DistrictEdge (bridgeDAG hXY none) X Y (otherVerts X Y)) a b → isLeft a → isLeft b := by
      intro a b hr
      induction hr with
      | refl => exact id
      | tail _ hst ih => intro ha; exact hstep_left hst (ih ha)
    exact hinv hreach (Or.inl rfl)
  rcases hYleft with hYX | ⟨i, hYA⟩
  · exact hXY hYX.symm
  · exact bridgeA_ne_Y hXY i hYA.symm

/-- Every bridge graph `H_e` (`opt = some (i₀, j₀)`) has NO valid adjustment set (`A(H_e) = ∅`). -/
lemma bridgeDAG_not_adjustable (i₀ : Fin (bridgeP n)) (j₀ : Fin (bridgeQ n)) :
    ¬ ∃ S, IsValidAdjSet (bridgeDAG hXY (some (i₀, j₀))) X Y S := by
  rw [adjustVLT_complete _ hXY (bridgeDAG_no_Y_to_X hXY (some (i₀, j₀)))]
  -- Compute `AdjustVLT (bridgeDAG (some (i₀, j₀))) X Y = otherVerts X Y`
  have hZ_eq : AdjustVLT (bridgeDAG hXY (some (i₀, j₀))) X Y = otherVerts X Y := by
    ext v
    unfold AdjustVLT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_otherVerts]
    have hnd_iff : (Sum.inl v : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∉
        de (bridgeDAG hXY (some (i₀, j₀))).edge {Sum.inl X, Sum.inl Y} ↔ v ≠ X ∧ v ≠ Y := by
      have hmem := bridgeDAG_descXY hXY (some (i₀, j₀)) v
      rw [mem_descXY] at hmem
      have hde : (Sum.inl v : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∈
          de (bridgeDAG hXY (some (i₀, j₀))).edge {Sum.inl X, Sum.inl Y} ↔
          Reaches (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inl X) (Sum.inl v) ∨
          Reaches (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inl Y) (Sum.inl v) := by
        unfold de; simp
      rw [hde, hmem, not_or]
    rw [hnd_iff]
    constructor
    · intro h; exact h.2
    · intro ⟨hvX, hvY⟩
      refine ⟨?_, hvX, hvY⟩
      rcases otherVerts_eq_bridgeA_or_bridgeB hXY (mem_otherVerts.mpr ⟨hvX, hvY⟩) with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Sum.inl Y, Or.inr rfl, Relation.ReflTransGen.single (Or.inr (Or.inl ⟨i, rfl, rfl⟩))⟩
      · exact ⟨Sum.inl X, Or.inl rfl, Relation.ReflTransGen.single (Or.inr (Or.inr ⟨j, rfl, rfl⟩))⟩
  rw [hZ_eq]
  have hndesc : ∀ v ∈ otherVerts X Y, v ∉ descXY (bridgeDAG hXY (some (i₀, j₀))) X Y := by
    intro v hv hdv
    rw [bridgeDAG_descXY] at hdv
    have ho := mem_otherVerts.mp hv
    rcases hdv with rfl | rfl <;> [exact ho.1 rfl; exact ho.2 rfl]
  rw [district_criterion _ hXY (bridgeDAG_no_Y_to_X hXY (some (i₀, j₀))) hndesc]
  push_neg
  -- District path `X — A_{i₀} — B_{j₀} — Y` in `D(otherVerts X Y)`!
  have hmk : ∀ {lu : Fin (bridgeP n + bridgeQ n + 1)} {u v : Fin n},
      u ≠ v →
      (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr lu) (Sum.inl u) →
      (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr lu) (Sum.inl v) →
      DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) u v := by
    intro lu u v huv h1 h2
    have hmem : ∀ w : Fin n, w ∈ insert X (insert Y (otherVerts X Y)) := fun w => by
      by_cases h1 : w = X; · subst h1; exact Finset.mem_insert_self _ _
      by_cases h2 : w = Y; · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_otherVerts.mpr ⟨h1, h2⟩))
    exact ⟨hmem u, hmem v, huv, Sum.inr lu,
      ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
      ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  have he1 : DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) X (bridgeA hXY i₀) :=
    hmk (bridgeA_ne_X hXY i₀).symm (Or.inl ⟨i₀, rfl, Or.inl rfl⟩) (Or.inl ⟨i₀, rfl, Or.inr rfl⟩)
  have he2 : DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) (bridgeA hXY i₀) (bridgeB hXY j₀) :=
    hmk (bridgeA_ne_B hXY i₀ j₀)
      (Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inl rfl⟩))
      (Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inr rfl⟩))
  have he3 : DistrictEdge (bridgeDAG hXY (some (i₀, j₀))) X Y (otherVerts X Y) (bridgeB hXY j₀) Y :=
    hmk (bridgeB_ne_Y hXY j₀)
      (Or.inr (Or.inl ⟨j₀, rfl, Or.inr rfl⟩))
      (Or.inr (Or.inl ⟨j₀, rfl, Or.inl rfl⟩))
  exact (Relation.ReflTransGen.single he1).trans ((Relation.ReflTransGen.single he2).trans (Relation.ReflTransGen.single he3))

/-- Exact zero-leakage theorem (Lemma L5.5(3)-(4)):
for every `(i₀, j₀)` and every query `q`:
- if `q.pair = bridgePair (i₀, j₀)`: `L*(H₀, q) = {∅}` and `L*(H_e, q) = ∅`;
- if `q.pair ≠ bridgePair (i₀, j₀)`: `L*(H_e, q) = L*(H₀, q)` identically! -/
lemma bridgeDAG_zero_leakage (i₀ : Fin (bridgeP n)) (j₀ : Fin (bridgeQ n)) (q : Query n) :
    (q.pair = bridgePair hXY (i₀, j₀) →
      MinPrimarySets (bridgeDAG hXY none) X Y q = {∅} ∧
      MinPrimarySets (bridgeDAG hXY (some (i₀, j₀))) X Y q = ∅) ∧
    (q.pair ≠ bridgePair hXY (i₀, j₀) →
      MinPrimarySets (bridgeDAG hXY (some (i₀, j₀))) X Y q =
      MinPrimarySets (bridgeDAG hXY none) X Y q) := by
  -- Forward-path characterization from observed vertices (identical in `none` and `some (i₀, j₀)`!)
  have hstep_Y : ∀ {opt} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      ¬ DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl Y) (Sum.inl t) := by
    intro opt t Obs ⟨w, hlw, hfw, _, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ _ =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl _ =>
        rcases hfw.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
        · exact hXY h.symm
        · exact bridgeA_ne_Y hXY i h.symm
        · exact bridgeB_ne_Y hXY j h.symm
  have hstep_X : ∀ {opt} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl X) (Sum.inl t) →
      t = Y ∧ Sum.inl X ∉ Obs := by
    intro opt t Obs ⟨w, hlw, hfw, hXav, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl m₁ =>
        have hmY : m₁ = Y := by
          rcases hfw.1 with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
          · rfl
          · exact absurd h.symm (bridgeA_ne_X hXY i)
          · exact absurd h.symm (bridgeB_ne_X hXY j)
        subst hmY
        cases rest with
        | nil => exact ⟨rfl, hXav⟩
        | @cons _ m₂ _ _ _ =>
          cases m₂ with
          | inr _ => exact False.elim hfw.2.1
          | inl _ =>
            rcases hfw.2.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
            · exact absurd h.symm hXY
            · exact absurd h.symm (bridgeA_ne_Y hXY i)
            · exact absurd h.symm (bridgeB_ne_Y hXY j)
  have hstep_A : ∀ {opt} {i : Fin (bridgeP n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl (bridgeA hXY i)) (Sum.inl t) →
      t = Y ∧ Sum.inl (bridgeA hXY i) ∉ Obs := by
    intro opt i t Obs ⟨w, hlw, hfw, hAav, _⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl m₁ =>
        have hmY : m₁ = Y := by
          rcases hfw.1 with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, h, _⟩
          · exact absurd h (bridgeA_ne_X hXY i)
          · rfl
          · exact absurd h (bridgeA_ne_B hXY i j)
        subst hmY
        cases rest with
        | nil => exact ⟨rfl, hAav⟩
        | @cons _ m₂ _ _ _ =>
          cases m₂ with
          | inr _ => exact False.elim hfw.2.1
          | inl _ =>
            rcases hfw.2.1 with ⟨h, _⟩ | ⟨i', h, _⟩ | ⟨j, h, _⟩
            · exact absurd h.symm hXY
            · exact absurd h.symm (bridgeA_ne_Y hXY i')
            · exact absurd h.symm (bridgeB_ne_Y hXY j)
  have hstep_B : ∀ {opt} {j : Fin (bridgeQ n)} {t : Fin n} {Obs : Set (Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1))},
      DirPathAvoid (bridgeDAG hXY opt).edge Obs (Sum.inl (bridgeB hXY j)) (Sum.inl t) →
      (t = X ∧ Sum.inl (bridgeB hXY j) ∉ Obs) ∨
      (t = Y ∧ Sum.inl (bridgeB hXY j) ∉ Obs ∧ Sum.inl X ∉ Obs) := by
    intro opt j t Obs ⟨w, hlw, hfw, hBav, hiw⟩
    cases w with
    | nil => exact absurd hlw (Nat.lt_irrefl 0)
    | @cons _ mid _ _ rest =>
      cases mid with
      | inr _ => exact False.elim hfw.1
      | inl m₁ =>
        have hmX : m₁ = X := by
          rcases hfw.1 with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨_, _, rfl⟩
          · exact absurd h (bridgeB_ne_X hXY j)
          · exact absurd h (bridgeA_ne_B hXY i j).symm
          · rfl
        subst hmX
        cases rest with
        | nil => exact Or.inl ⟨rfl, hBav⟩
        | @cons _ m₂ _ h' r' =>
          have hXt := hstep_X ⟨.cons h' r', Nat.succ_pos _, hfw.2, hiw.1, hiw.2⟩
          exact Or.inr ⟨hXt.1, hBav, hXt.2⟩
  -- Helper: lift any confounding arc from `H₀` (`none`) to `H_e` (`some (i₀, j₀)`)
  have hmono_arc : ∀ {P Q : Fin n} {T : Finset (Fin n)},
      HasConfoundingArc (bridgeDAG hXY none) P Q T →
      HasConfoundingArc (bridgeDAG hXY (some (i₀, j₀))) P Q T := by
    intro P Q T ⟨c, ⟨w₁, hl₁, hf₁, ha₁, hi₁⟩, ⟨w₂, hl₂, hf₂, ha₂, hi₂⟩⟩
    have hedge_mono : ∀ {a b}, (bridgeDAG hXY none).edge a b → (bridgeDAG hXY (some (i₀, j₀))).edge a b := by
      intro a b hab
      cases a with
      | inl _ =>
        cases b with
        | inr _ => exact hab
        | inl _ => exact hab
      | inr _ =>
        cases b with
        | inr _ => exact hab
        | inl _ =>
          rcases hab with h1 | h2 | ⟨_, _, hnone, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · cases hnone
    have hmap_dp : ∀ {a b} (w : DAGWalk (bridgeDAG hXY none).edge a b),
        w.AllFwd → 0 < w.length → a ∉ obsSet (insert P (insert Q T)) →
        DAGWalk.InternalSatisfies (fun z => z ∉ obsSet (insert P (insert Q T))) w →
        DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert P (insert Q T))) a b := by
      intro a b w hfw hlw hav hiw
      have hlen_map : ∀ {x y} (w' : DAGWalk (bridgeDAG hXY none).edge x y),
          (w'.map (fun _ _ e => hedge_mono e)).length = w'.length := by
        intro x y w'
        induction w' with
        | nil => rfl
        | cons _ _ ih => simp [DAGWalk.map, ih]
      refine ⟨w.map (fun _ _ e => hedge_mono e), by rw [hlen_map]; exact hlw, ?_, hav, ?_⟩
      · clear hlw hav hiw
        induction w with
        | nil => trivial
        | cons _ _ ih => exact ⟨hedge_mono hfw.1, ih hfw.2⟩
      · clear hfw hlw hav
        induction w with
        | nil => trivial
        | @cons _ mid _ _ rest ih =>
          cases rest with
          | nil => trivial
          | cons _ _ => exact ⟨hiw.1, ih hiw.2⟩
    exact ⟨c, hmap_dp w₁ hf₁ hl₁ ha₁ hi₁, hmap_dp w₂ hf₂ hl₂ ha₂ hi₂⟩
  -- Key 5-case zero-leakage equivalence for EVERY pair `{P, Q} ≠ {A_{i₀}, B_{j₀}}` and EVERY `T`!
  have harc_eq_off : ∀ {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      ¬ ((P = bridgeA hXY i₀ ∧ Q = bridgeB hXY j₀) ∨ (P = bridgeB hXY j₀ ∧ Q = bridgeA hXY i₀)) →
      (HasConfoundingArc (bridgeDAG hXY (some (i₀, j₀))) P Q T ↔
        HasConfoundingArc (bridgeDAG hXY none) P Q T) := by
    intro P Q hPQ T hne_br
    constructor
    · intro harc
      rcases confoundingArc_exists_branch_peak (bridgeDAG hXY (some (i₀, j₀))) hPQ harc with
        ⟨c, a₁, b₁, hc_av, hca, hcb, hab₁, ha_path, hb_path⟩
      -- Helper constructors for `H₀` confounding arcs
      have hmk1_0 : ∀ {lu : Fin (bridgeP n + bridgeQ n + 1)} {U V : Fin n},
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl U) →
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl V) →
          HasConfoundingArc (bridgeDAG hXY none) U V T := fun {lu} _ _ h1 h2 =>
        ⟨Sum.inr lu,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
      have hmk2_0 : ∀ {lu : Fin (bridgeP n + bridgeQ n + 1)} {U M V : Fin n},
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl U) →
          (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl M) →
          (bridgeDAG hXY none).edge (Sum.inl M) (Sum.inl V) →
          (Sum.inl M : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∉ obsSet (insert U (insert V T)) →
          HasConfoundingArc (bridgeDAG hXY none) U V T := fun {lu} _ _ _ h1 h2 h3 hMav =>
        ⟨Sum.inr lu,
          ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl h2) (.cons (Or.inl h3) .nil), Nat.succ_pos _, ⟨h2, h3, trivial⟩,
            inr_not_mem_obsSet, ⟨hMav, trivial⟩⟩⟩
      cases c with
      | inl cv =>
        -- Every observed vertex in `bridgeDAG` has out-degree ≤ 1, contradicting `hab₁`!
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        exfalso
        rcases hca with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
        · rcases hcb with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
          · exact hab₁ rfl
          · exact bridgeA_ne_X hXY i h.symm
          · exact bridgeB_ne_X hXY j h.symm
        · rcases hcb with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, h, _⟩
          · exact bridgeA_ne_X hXY i h
          · exact hab₁ rfl
          · exact bridgeA_ne_B hXY i j h
        · rcases hcb with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨_, _, rfl⟩
          · exact bridgeB_ne_X hXY j h
          · exact bridgeA_ne_B hXY i j h.symm
          · exact hab₁ rfl
      | inr lu =>
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        -- Helper: if `lu ≠ bridgeUbr n`, every edge in `some (i₀, j₀)` from `lu` or any `inl` IS ALREADY an edge of `none`!
        have hlift_not_ubr : lu ≠ bridgeUbr n → HasConfoundingArc (bridgeDAG hXY none) P Q T := by
          intro hlune
          have hca0 : (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl va) := by
            rcases hca with h1 | h2 | ⟨_, _, _, hlu, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact absurd hlu hlune
          have hcb0 : (bridgeDAG hXY none).edge (Sum.inr lu) (Sum.inl vb) := by
            rcases hcb with h1 | h2 | ⟨_, _, _, hlu, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact absurd hlu hlune
          -- Observed-to-observed edges are identical in `none` and `some (i₀, j₀)`!
          have hobs_dp : ∀ {s t : Fin n},
              DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert P (insert Q T))) (Sum.inl s) (Sum.inl t) →
              DirPathAvoid (bridgeDAG hXY none).edge (obsSet (insert P (insert Q T))) (Sum.inl s) (Sum.inl t) := by
            intro s t ⟨w, hlw, hfw, hav, hiw⟩
            have hconv : ∀ {x y : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)}
                (w' : DAGWalk (bridgeDAG hXY (some (i₀, j₀))).edge x y),
                (∃ u : Fin n, x = Sum.inl u) → w'.AllFwd →
                ∃ w0 : DAGWalk (bridgeDAG hXY none).edge x y, w0.length = w'.length ∧ w0.AllFwd ∧
                  (DAGWalk.InternalSatisfies (fun z => z ∉ obsSet (insert P (insert Q T))) w' →
                    DAGWalk.InternalSatisfies (fun z => z ∉ obsSet (insert P (insert Q T))) w0) := by
              intro x y w'
              induction w' with
              | nil => intro _ _; exact ⟨.nil, rfl, trivial, fun _ => trivial⟩
              | @cons x₁ mid y₁ _ rest ih =>
                intro ⟨u, hx⟩ hfw'
                subst hx
                cases mid with
                | inr _ => exact False.elim hfw'.1
                | inl m₁ =>
                  have he0 : (bridgeDAG hXY none).edge (Sum.inl u) (Sum.inl m₁) := hfw'.1
                  rcases ih ⟨m₁, rfl⟩ hfw'.2 with ⟨w0, hlen0, hfwd0, hint0⟩
                  refine ⟨.cons (Or.inl he0) w0, by simp [hlen0], ⟨he0, hfwd0⟩, fun hi' => ?_⟩
                  cases rest with
                  | nil =>
                    cases w0 with
                    | nil => trivial
                    | cons _ _ => simp at hlen0
                  | cons _ _ =>
                    cases w0 with
                    | nil => simp at hlen0
                    | cons _ _ => exact ⟨hi'.1, hint0 hi'.2⟩
            rcases hconv w ⟨s, rfl⟩ hfw with ⟨w0, hlen0, hfwd0, hint0⟩
            exact ⟨w0, hlen0 ▸ hlw, hfwd0, hav, hint0 hiw⟩
          have ha0 : DirPathAvoid (bridgeDAG hXY none).edge (obsSet (insert P (insert Q T))) (Sum.inr lu) (Sum.inl P) := by
            rcases ha_path with heq | hdp
            · have h : va = P := Sum.inl.inj heq; subst va
              exact ⟨.cons (Or.inl hca0) .nil, Nat.succ_pos 0, ⟨hca0, trivial⟩, inr_not_mem_obsSet, trivial⟩
            · rcases hobs_dp hdp with ⟨w0, hlw0, hfw0, hav0, hiw0⟩
              refine ⟨.cons (Or.inl hca0) w0, Nat.succ_pos _, ⟨hca0, hfw0⟩, inr_not_mem_obsSet, ?_⟩
              cases w0 with
              | nil => exact absurd hlw0 (Nat.lt_irrefl 0)
              | cons _ _ => exact ⟨hav0, hiw0⟩
          have hb0 : DirPathAvoid (bridgeDAG hXY none).edge (obsSet (insert P (insert Q T))) (Sum.inr lu) (Sum.inl Q) := by
            rcases hb_path with heq | hdp
            · have h : vb = Q := Sum.inl.inj heq; subst vb
              exact ⟨.cons (Or.inl hcb0) .nil, Nat.succ_pos 0, ⟨hcb0, trivial⟩, inr_not_mem_obsSet, trivial⟩
            · rcases hobs_dp hdp with ⟨w0, hlw0, hfw0, hav0, hiw0⟩
              refine ⟨.cons (Or.inl hcb0) w0, Nat.succ_pos _, ⟨hcb0, hfw0⟩, inr_not_mem_obsSet, ?_⟩
              cases w0 with
              | nil => exact absurd hlw0 (Nat.lt_irrefl 0)
              | cons _ _ => exact ⟨hav0, hiw0⟩
          exact ⟨Sum.inr lu, ha0, hb0⟩
        by_cases hlub : lu = bridgeUbr n
        · -- Peak is `U_br`: check the 5 non-bridge pairs and witness each in `H₀`!
          subst lu
          have hva_br : va = bridgeA hXY i₀ ∨ va = bridgeB hXY j₀ := by
            rcases hca with ⟨i, heq, _⟩ | ⟨j, heq, _⟩ | ⟨i', j', hopt, _, h⟩
            · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUbr] at this; omega
            · have := congrArg Fin.val heq; simp [bridgeUY, bridgeUbr] at this; omega
            · injection hopt with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact h
          have hvb_br : vb = bridgeA hXY i₀ ∨ vb = bridgeB hXY j₀ := by
            rcases hcb with ⟨i, heq, _⟩ | ⟨j, heq, _⟩ | ⟨i', j', hopt, _, h⟩
            · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUbr] at this; omega
            · have := congrArg Fin.val heq; simp [bridgeUY, bridgeUbr] at this; omega
            · injection hopt with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact h
          -- Ordered helper: `A_{i₀} →* U` and `B_{j₀} →* V` (`U ≠ V`, `{U, V} ≠ {A_{i₀}, B_{j₀}}`) implies arc in `H₀`!
          have h5cases : ∀ {U V : Fin n}, U ≠ V →
              ¬ ((U = bridgeA hXY i₀ ∧ V = bridgeB hXY j₀) ∨ (U = bridgeB hXY j₀ ∧ V = bridgeA hXY i₀)) →
              (Sum.inl (bridgeA hXY i₀) = (Sum.inl U : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∨
                DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert U (insert V T)))
                  (Sum.inl (bridgeA hXY i₀)) (Sum.inl U)) →
              (Sum.inl (bridgeB hXY j₀) = (Sum.inl V : Fin n ⊕ Fin (bridgeP n + bridgeQ n + 1)) ∨
                DirPathAvoid (bridgeDAG hXY (some (i₀, j₀))).edge (obsSet (insert U (insert V T)))
                  (Sum.inl (bridgeB hXY j₀)) (Sum.inl V)) →
              HasConfoundingArc (bridgeDAG hXY none) U V T := by
            intro U V hUV hneUV hAU hBV
            rcases hAU with hUA | hAdp <;> rcases hBV with hVB | hBdp
            · exact absurd (Or.inl ⟨(Sum.inl.inj hUA).symm, (Sum.inl.inj hVB).symm⟩) hneUV
            · have hUeq : U = bridgeA hXY i₀ := (Sum.inl.inj hUA).symm
              subst U
              rcases hstep_B hBdp with ⟨hVX, _⟩ | ⟨hVY, _, hXav⟩
              · subst V
                -- `{A_{i₀}, X}`: already in `H₀` via `U^X_{i₀}`!
                exact hmk1_0 (lu := bridgeUX i₀) (Or.inl ⟨i₀, rfl, Or.inr rfl⟩) (Or.inl ⟨i₀, rfl, Or.inl rfl⟩)
              · subst V
                -- `{A_{i₀}, Y}` with `X ∉ Obs`: already in `H₀` via `U^X_{i₀} → X → Y`!
                exact hmk2_0 (lu := bridgeUX i₀) (M := X)
                  (Or.inl ⟨i₀, rfl, Or.inr rfl⟩) (Or.inl ⟨i₀, rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, rfl⟩) hXav
            · rcases hstep_A hAdp with ⟨hUY, _⟩
              have hVeq : V = bridgeB hXY j₀ := (Sum.inl.inj hVB).symm
              subst U; subst V
              -- `{Y, B_{j₀}}`: already in `H₀` via `U^Y_{j₀}`!
              exact hmk1_0 (lu := bridgeUY j₀) (Or.inr (Or.inl ⟨j₀, rfl, Or.inl rfl⟩)) (Or.inr (Or.inl ⟨j₀, rfl, Or.inr rfl⟩))
            · rcases hstep_A hAdp with ⟨hUY, hAav⟩
              rcases hstep_B hBdp with ⟨hVX, _⟩ | ⟨hVY, _, _⟩
              · subst U; subst V
                -- `{Y, X}` with `A_{i₀} ∉ Obs`: already in `H₀` via `U^X_{i₀} → A_{i₀} → Y`!
                rw [hasConfoundingArc_symm]
                exact hmk2_0 (lu := bridgeUX i₀) (M := bridgeA hXY i₀)
                  (Or.inl ⟨i₀, rfl, Or.inl rfl⟩) (Or.inl ⟨i₀, rfl, Or.inr rfl⟩)
                  (Or.inr (Or.inl ⟨i₀, rfl, rfl⟩))
                  (by rwa [Finset.insert_comm X Y T])
              · exact absurd (hUY.trans hVY.symm) hUV
          rcases hva_br with hva | hva <;> rcases hvb_br with hvb | hvb
          · subst va; subst vb; exact absurd rfl hab₁
          · subst va; subst vb; exact h5cases hPQ hne_br ha_path hb_path
          · subst va; subst vb
            rw [Finset.insert_comm P Q T] at ha_path hb_path
            rw [hasConfoundingArc_symm]
            exact h5cases hPQ.symm
              (fun h => hne_br (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)))
              hb_path ha_path
          · subst va; subst vb; exact absurd rfl hab₁
        · exact hlift_not_ubr hlub
    · exact hmono_arc
  -- Also characterize `A_{i₀} ↔ B_{j₀}` in `H₀` (FALSE) vs `H_e` (TRUE)!
  have hno_br_0 : ∀ T : Finset (Fin n), ¬ HasConfoundingArc (bridgeDAG hXY none) (bridgeA hXY i₀) (bridgeB hXY j₀) T := by
    intro T harc
    rcases confoundingArc_exists_branch_peak (bridgeDAG hXY none) (bridgeA_ne_B hXY i₀ j₀) harc with
      ⟨c, a₁, b₁, _, hca, hcb, hab₁, ha_path, hb_path⟩
    cases c with
    | inl cv =>
      cases a₁ with | inr _ => exact False.elim hca | inl va =>
      cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
      rcases hca with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · rcases hcb with ⟨_, rfl⟩ | ⟨i, h, _⟩ | ⟨j, h, _⟩
        · exact hab₁ rfl
        · exact bridgeA_ne_X hXY i h.symm
        · exact bridgeB_ne_X hXY j h.symm
      · rcases hcb with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨j, h, _⟩
        · exact bridgeA_ne_X hXY i h
        · exact hab₁ rfl
        · exact bridgeA_ne_B hXY i j h
      · rcases hcb with ⟨h, _⟩ | ⟨i, h, _⟩ | ⟨_, _, rfl⟩
        · exact bridgeB_ne_X hXY j h
        · exact bridgeA_ne_B hXY i j h.symm
        · exact hab₁ rfl
    | inr lu =>
      cases a₁ with | inr _ => exact False.elim hca | inl va =>
      cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
      rcases hca with ⟨i, hlu, _⟩ | ⟨j, hlu, hva | hva⟩ | ⟨_, _, hnone, _⟩
      · -- `lu = U^X_i`: `vb ∈ {X, A_i}` can only reach `{X, A_i, Y}`, NEVER `B_{j₀}`!
        subst lu
        rcases hcb with ⟨i', heq, hvb | hvb⟩ | ⟨j', heq, _⟩ | ⟨_, _, hnone, _⟩
        · subst vb
          rcases hb_path with h | hdp
          · exact bridgeB_ne_X hXY j₀ (Sum.inl.inj h).symm
          · exact bridgeB_ne_Y hXY j₀ (hstep_X hdp).1
        · subst vb
          rcases hb_path with h | hdp
          · exact bridgeA_ne_B hXY i' j₀ (Sum.inl.inj h)
          · exact bridgeB_ne_Y hXY j₀ (hstep_A hdp).1
        · have := congrArg Fin.val heq; simp [bridgeUX, bridgeUY] at this; omega
        · cases hnone
      · -- `lu = U^Y_j`, `va = Y`: reaches only `Y`, NEVER `A_{i₀}`!
        subst va
        rcases ha_path with h | hdp
        · exact bridgeA_ne_Y hXY i₀ (Sum.inl.inj h).symm
        · exact hstep_Y hdp
      · -- `lu = U^Y_j`, `va = B_j`: reaches only `{B_j, X, Y}`, NEVER `A_{i₀}`!
        subst va
        rcases ha_path with h | hdp
        · exact bridgeA_ne_B hXY i₀ j (Sum.inl.inj h).symm
        · rcases hstep_B hdp with ⟨h, _⟩ | ⟨h, _, _⟩
          · exact bridgeA_ne_X hXY i₀ h
          · exact bridgeA_ne_Y hXY i₀ h
      · cases hnone
  have hyes_br_e : ∀ T : Finset (Fin n),
      HasConfoundingArc (bridgeDAG hXY (some (i₀, j₀))) (bridgeA hXY i₀) (bridgeB hXY j₀) T := by
    intro T
    have h1 : (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr (bridgeUbr n)) (Sum.inl (bridgeA hXY i₀)) :=
      Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inl rfl⟩)
    have h2 : (bridgeDAG hXY (some (i₀, j₀))).edge (Sum.inr (bridgeUbr n)) (Sum.inl (bridgeB hXY j₀)) :=
      Or.inr (Or.inr ⟨i₀, j₀, rfl, rfl, Or.inr rfl⟩)
    exact ⟨Sum.inr (bridgeUbr n),
      ⟨.cons (Or.inl h1) .nil, Nat.succ_pos 0, ⟨h1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
      ⟨.cons (Or.inl h2) .nil, Nat.succ_pos 0, ⟨h2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  constructor
  · intro hpair
    have hp := (bridgePair_eq_iff hXY q.pair i₀ j₀).mp hpair
    constructor
    · -- `L*(H₀, q) = {∅}`
      have hno0 : ∀ T, ¬ HasConfoundingArc (bridgeDAG hXY none) q.pair.fst q.pair.snd T := by
        intro T harc
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at harc; exact hno_br_0 T harc
        · rw [h1, h2, hasConfoundingArc_symm] at harc; exact hno_br_0 T harc
      ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
      have h0adm : IsAdmissibleBlocker (bridgeDAG hXY none) X Y q ∅ :=
        ⟨Finset.disjoint_empty_left _, hno0 _⟩
      constructor
      · rintro ⟨_, hmin⟩; by_contra hne
        exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0adm
      · rintro rfl; exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
    · -- `L*(H_e, q) = ∅`
      apply Finset.eq_empty_of_forall_notMem
      intro C hC
      apply ((mem_minPrimarySets _ X Y).mp hC).1.2
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hyes_br_e _
      · rw [h1, h2, hasConfoundingArc_symm]; exact hyes_br_e _
  · intro hne
    have hne_br : ¬ ((q.pair.fst = bridgeA hXY i₀ ∧ q.pair.snd = bridgeB hXY j₀) ∨
        (q.pair.fst = bridgeB hXY j₀ ∧ q.pair.snd = bridgeA hXY i₀)) :=
      fun h => hne ((bridgePair_eq_iff hXY q.pair i₀ j₀).mpr h)
    have hdesc_eq : descXY (bridgeDAG hXY (some (i₀, j₀))) X Y = descXY (bridgeDAG hXY none) X Y := by
      ext v; simp [bridgeDAG_descXY]
    have hadm_iff : ∀ C, IsAdmissibleBlocker (bridgeDAG hXY (some (i₀, j₀))) X Y q C ↔
        IsAdmissibleBlocker (bridgeDAG hXY none) X Y q C := by
      intro C
      unfold IsAdmissibleBlocker
      rw [hdesc_eq, harc_eq_off (ne_of_lt q.pair.hlt) _ hne_br]
    ext C
    rw [mem_minPrimarySets, mem_minPrimarySets]
    simp_rw [hadm_iff]

end BipartiteStarBridge

/-- Bridge multiplicity `M(n) = max(1, ⌊(n-2)²/4⌋)` for Theorem B3. -/
def bridgeMult (n : ℕ) : ℕ := max 1 ((n - 2) ^ 2 / 4)

lemma bridgeMult_pos (n : ℕ) : 0 < bridgeMult n := by
  unfold bridgeMult; omega

/-- Theorem B3: Adaptive `Ω(n²)` Query-Complexity Lower Bound under Model (i) (both Interp. A and B):
1. TV bound (all `0 ≤ ε < 1/2`, `0 ≤ η < 1/2`, including `ε = 0`):
   `M(n) * (1 - 2η) ≤ (1 - 2ε) * B`.
2. KL bound (all `0 < ε < 1/2`, `0 < η < 1/2`):
   `M(n) * dKL(η) ≤ dKL(ε) * B`. -/
theorem model1_lower_bound (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    ((bridgeMult n : ℝ) * (1 - 2 * η) ≤ (1 - 2 * ε) * (B : ℝ)) ∧
    (0 < ε → 0 < η → (bridgeMult n : ℝ) * dKL η ≤ dKL ε * (B : ℝ)) := by
  by_cases hn4 : 4 ≤ n
  · have hres := bridge_family_lower_bound mode
      (I := Fin (bridgeP n) × Fin (bridgeQ n))
      (bridgePair hXY) (bridgePair_inj hXY)
      (bridgeDAG hXY none) (bridgeDAG_no_Y_to_X hXY none)
      (fun e => bridgeDAG hXY (some e)) (fun e => bridgeDAG_no_Y_to_X hXY (some e))
      ⟨otherVerts X Y, bridgeBaseDAG_valid hXY⟩
      (fun e => bridgeDAG_not_adjustable hXY e.1 e.2)
      (fun e q hq => (bridgeDAG_zero_leakage hXY e.1 e.2 q).1 hq)
      (fun e q hq => (bridgeDAG_zero_leakage hXY e.1 e.2 q).2 hq)
      hε0 hε1 hη0 hη1 hach
    have hcard : Fintype.card (Fin (bridgeP n) × Fin (bridgeQ n)) = bridgeMult n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, bridgeP_mul_bridgeQ]
      unfold bridgeMult
      have hge1 : 1 ≤ (n - 2) ^ 2 / 4 := by
        have h2 : 2 ≤ n - 2 := by omega
        have hsq : 4 ≤ (n - 2) ^ 2 := by nlinarith
        omega
      omega
    rwa [hcard] at hres
  · have hres := bridge_family_lower_bound mode
      (I := Unit)
      (fun _ => pairXY hXY) (fun _ _ _ => rfl)
      (smallBaseDAG hXY) (smallBaseDAG_no_Y_to_X hXY)
      (fun _ => smallUnadjDAG hXY) (fun _ => smallUnadjDAG_no_Y_to_X hXY)
      ⟨∅, smallBaseDAG_valid_empty hXY⟩
      (fun _ => smallUnadjDAG_not_adjustable hXY)
      (fun _ q hq => ⟨smallBaseDAG_minPrimarySets hXY q, (smallUnadjDAG_minPrimarySets hXY q).1 hq⟩)
      (fun _ q hq => by rw [(smallUnadjDAG_minPrimarySets hXY q).2 hq, smallBaseDAG_minPrimarySets hXY q])
      hε0 hε1 hη0 hη1 hach
    have hcard : Fintype.card Unit = bridgeMult n := by
      simp only [Fintype.card_unit, bridgeMult]
      have hsq : (n - 2) ^ 2 / 4 ≤ 1 := by
        have : n - 2 ≤ 1 := by omega
        have : (n - 2) ^ 2 ≤ 1 := by nlinarith
        omega
      omega
    rwa [hcard] at hres

end AdaptiveKLAndBridges

/-!
## Section 6: Formal Refutations of Verbatim Specification Ambiguities & Source-Paper Bugs (Props E1–E4c)
-/

section FormalRefutations

private lemma fin3_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  rcases v with ⟨_ | _ | _ | _, hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin4_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  rcases v with ⟨_ | _ | _ | _ | _, hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-! ### Proposition E1: Literal Biconditional Trivialization at `n = 2` -/

/-- Prop E1: At `n = 2`, the 0-query constant protocol `π_∅ = halt (some ∅)` achieves probability `1`
under the verbatim `LiteralCorrect` biconditional on EVERY causal DAG `G` (even without `Y ≁ X`, for
any noise kernel `N`), while failing intended `Correct` with probability `1` on `smallUnadjDAG`. -/
theorem literal_biconditional_trivialization_n2 (mode : OracleMode) {X Y : Fin 2} (hXY : X ≠ Y) :
    let π_empty : RandProtocol (Query 2) (Answer 2 mode) (Output 2) 0 :=
      RandProtocol.ofDet (.halt (some ∅)) trivial
    (∀ (m : ℕ) (G : CausalDAG 2 m) (N : NoiseKernel (Query 2) (Answer 2 mode)),
      evalRand π_empty N (LiteralCorrect G X Y) = 1) ∧
    (∀ (N : NoiseKernel (Query 2) (Answer 2 mode)),
      evalRand π_empty N (Correct (smallUnadjDAG hXY) X Y) = 0) := by
  intro π_empty
  constructor
  · intro m G N
    rw [evalRand_ofDet]
    have hlit : LiteralCorrect G X Y (some ∅) := by
      unfold LiteralCorrect
      constructor
      · rintro ⟨S, hS, _⟩; exact ⟨S, hS⟩
      · rintro ⟨S, hS⟩
        have hS0 : S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro v hv
          have hvXY : v = X ∨ v = Y := by omega
          rcases hvXY with rfl | rfl
          · exact hS.1 hv
          · exact hS.2.1 hv
        exact ⟨∅, hS0 ▸ hS, rfl⟩
    simp [evalProb, evalProbAt, hlit]
  · intro N
    rw [evalRand_ofDet]
    have hnot : ¬ Correct (smallUnadjDAG hXY) X Y (some ∅) := by
      rintro (⟨hA, _⟩ | ⟨_, hnone⟩)
      · exact smallUnadjDAG_not_adjustable hXY hA
      · cases hnone
    simp [evalProb, evalProbAt, hnot]

/-! ### Proposition E2: Necessity of Causal-Direction Assumption (`n = 3`) -/

def gFwd3 : CausalDAG 3 0 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v => if v = 0 then 0 else if v = 2 then 1 else 2
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr i => exact Fin.elim0 i
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

def gRev3 : CausalDAG 3 0 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v => if v = 1 then 0 else if v = 2 then 1 else 2
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr i => exact Fin.elim0 i
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma gFwd3_valid_iff (S : Finset (Fin 3)) :
    IsValidAdjSet gFwd3 0 1 S ↔ S = ∅ := by
  constructor
  · intro hS
    have h2cn : (Sum.inl 2 : Fin 3 ⊕ Fin 0) ∈ cn gFwd3 0 1 :=
      ⟨by decide, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
        Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)⟩
    have h2forb : (Sum.inl 2 : Fin 3 ⊕ Fin 0) ∈ forb gFwd3 0 1 :=
      ⟨Sum.inl 2, h2cn, Relation.ReflTransGen.refl⟩
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    rcases fin3_cases v with rfl | rfl | rfl
    · exact hS.1 hv
    · exact hS.2.1 hv
    · exact hS.2.2.1 2 hv h2forb
  · rintro rfl
    refine ⟨by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    intro w _ _
    cases w with
    | @cons _ mid _ h1 _ =>
      have h2cn : (Sum.inl 2 : Fin 3 ⊕ Fin 0) ∈ cn gFwd3 0 1 :=
        ⟨by decide, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
          Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)⟩
      cases mid with
      | inr i => exact Fin.elim0 i
      | inl mv =>
        rcases h1 with ⟨he, hnot⟩ | ⟨he, _⟩
        · rcases he with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hnot ⟨rfl, h2cn⟩
          · exact absurd h (by decide)
        · rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

lemma gRev3_valid_iff (S : Finset (Fin 3)) :
    IsValidAdjSet gRev3 0 1 S ↔ S = {2} := by
  have hcn_empty : ∀ x, x ∉ cn gRev3 0 1 := by
    rintro x ⟨_, h0x, hx1⟩
    have hle := reaches_topo_le gRev3.acyclic (h0x.trans hx1)
    simp [gRev3] at hle
  constructor
  · intro hS
    have h2in : (2 : Fin 3) ∈ S := by
      by_contra h2not
      have he1 : pbdRel gRev3 0 1 (Sum.inl 2) (Sum.inl 0) :=
        ⟨Or.inr ⟨rfl, rfl⟩, fun h => hcn_empty _ h.2⟩
      have he2 : pbdRel gRev3 0 1 (Sum.inl 1) (Sum.inl 2) :=
        ⟨Or.inl ⟨rfl, rfl⟩, fun h => hcn_empty _ h.2⟩
      let w : DAGWalk (pbdRel gRev3 0 1) (Sum.inl 0) (Sum.inl 1) :=
        .cons (Or.inr he1) (.cons (Or.inr he2) .nil)
      have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
      have hopen : IsAncOpen (pbdRel gRev3 0 1) (obsSet S) w := by
        dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
        have hnc : ¬ (pbdRel gRev3 0 1 (Sum.inl 0) (Sum.inl 2) ∧
            pbdRel gRev3 0 1 (Sum.inl 1) (Sum.inl 2)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) he1 hc.1
        rw [if_neg hnc]; exact ⟨by simp [obsSet, h2not], trivial⟩
      exact hS.2.2.2 w hsimp hopen
    ext v
    rw [Finset.mem_singleton]
    constructor
    · intro hv
      rcases fin3_cases v with rfl | rfl | rfl
      · exact absurd hv hS.1
      · exact absurd hv hS.2.1
      · rfl
    · rintro rfl; exact h2in
  · rintro rfl
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro _ _ ⟨c, hc, _⟩; exact hcn_empty c hc
    · intro w hsimp hopen
      cases w with
      | @cons _ mid _ h1 rest =>
        cases mid with
        | inr i => exact Fin.elim0 i
        | inl mv =>
          have hmv2 : mv = 2 := by
            rcases h1 with ⟨he, _⟩ | ⟨he, _⟩
            · rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
            · rcases he with ⟨_, h⟩ | ⟨rfl, _⟩
              · exact absurd h (by decide)
              · rfl
          subst mv
          cases rest with
          | @cons _ nxt _ h2 rest2 =>
            cases nxt with
            | inr i => exact Fin.elim0 i
            | inl nv =>
              have hnv : nv = 0 ∨ nv = 1 := by
                rcases h2 with ⟨he, _⟩ | ⟨he, _⟩
                · rcases he with ⟨h, _⟩ | ⟨_, rfl⟩
                  · exact absurd h (by decide)
                  · exact Or.inl rfl
                · rcases he with ⟨rfl, _⟩ | ⟨_, h⟩
                  · exact Or.inr rfl
                  · exact absurd h (by decide)
              rcases hnv with rfl | rfl
              · simp only [DAGWalk.IsSimple, DAGWalk.support, List.nodup_cons, List.mem_cons, not_or] at hsimp
                cases rest2 with
                | cons _ _ => exact hsimp.1.2 (by simp [DAGWalk.support])
              · dsimp [IsAncOpen, DAGWalk.IsOpenWith] at hopen
                have hnc : ¬ (pbdRel gRev3 0 1 (Sum.inl 0) (Sum.inl 2) ∧
                    pbdRel gRev3 0 1 (Sum.inl 1) (Sum.inl 2)) := by
                  rintro ⟨h02, _⟩
                  rcases h02.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
                rw [if_neg hnc] at hopen
                exact hopen.1 (mem_obsSet.mpr (Finset.mem_singleton_self 2))

/-- Prop E2: Without `Y ≁ X`, even noiselessly (`ε = δ = 0`) at ANY budget `B`, `gFwd3 = (0 → 2 → 1)`
and `gRev3 = (1 → 2 → 0)` have identical primary-set oracles `{∅}` on every query, yet non-empty
disjoint adjustment-set families `{∅}` vs `{{2}}`, forcing `η ≥ 1/2` under both `Correct` and `LiteralCorrect`. -/
theorem causal_direction_necessity_n3 (mode : OracleMode) (B : ℕ)
    (π : RandProtocol (Query 3) (Answer 3 mode) (Output 3) B) :
    (∀ q : Query 3, MinPrimarySets gFwd3 0 1 q = {∅} ∧ MinPrimarySets gRev3 0 1 q = {∅}) ∧
    (∃ (O : Query 3 → Answer 3 mode) (N₀ : NoiseKernel (Query 3) (Answer 3 mode)),
      IsValidOracle mode gFwd3 0 1 O ∧ IsValidOracle mode gRev3 0 1 O ∧
      ObeysModel1 O 0 N₀ ∧ ObeysModel2Det mode O 0 N₀ ∧
      min (evalRand π N₀ (Correct gFwd3 0 1)) (evalRand π N₀ (Correct gRev3 0 1)) ≤ 1 / 2 ∧
      min (evalRand π N₀ (LiteralCorrect gFwd3 0 1)) (evalRand π N₀ (LiteralCorrect gRev3 0 1)) ≤ 1 / 2) := by
  have hnoarc_fwd : ∀ {P Q : Fin 3}, P ≠ Q → ∀ T, ¬ HasConfoundingArc gFwd3 P Q T := by
    intro P Q hPQ T harc
    rcases confoundingArc_exists_branch_peak gFwd3 hPQ harc with ⟨c, a₁, b₁, _, hca, hcb, hab₁, _, _⟩
    cases c with | inr i => exact Fin.elim0 i | inl cv =>
    cases a₁ with | inr i => exact Fin.elim0 i | inl va =>
    cases b₁ with | inr i => exact Fin.elim0 i | inl vb =>
    rcases hca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcb with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hab₁ rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hab₁ rfl
  have hnoarc_rev : ∀ {P Q : Fin 3}, P ≠ Q → ∀ T, ¬ HasConfoundingArc gRev3 P Q T := by
    intro P Q hPQ T harc
    rcases confoundingArc_exists_branch_peak gRev3 hPQ harc with ⟨c, a₁, b₁, _, hca, hcb, hab₁, _, _⟩
    cases c with | inr i => exact Fin.elim0 i | inl cv =>
    cases a₁ with | inr i => exact Fin.elim0 i | inl va =>
    cases b₁ with | inr i => exact Fin.elim0 i | inl vb =>
    rcases hca with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcb with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hab₁ rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hab₁ rfl
  have hmin : ∀ q : Query 3, MinPrimarySets gFwd3 0 1 q = {∅} ∧ MinPrimarySets gRev3 0 1 q = {∅} := by
    intro q
    constructor
    · ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
      have h0 : IsAdmissibleBlocker gFwd3 0 1 q ∅ :=
        ⟨Finset.disjoint_empty_left _, hnoarc_fwd (ne_of_lt q.pair.hlt) _⟩
      constructor
      · rintro ⟨_, hmin⟩; by_contra hne
        exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0
      · rintro rfl; exact ⟨h0, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
    · ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
      have h0 : IsAdmissibleBlocker gRev3 0 1 q ∅ :=
        ⟨Finset.disjoint_empty_left _, hnoarc_rev (ne_of_lt q.pair.hlt) _⟩
      constructor
      · rintro ⟨_, hmin⟩; by_contra hne
        exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0
      · rintro rfl; exact ⟨h0, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
  refine ⟨hmin, ?_⟩
  let a_blk : Answer 3 mode := match mode with | .familySet => {∅} | .singleSet => some ∅
  let O : Query 3 → Answer 3 mode := fun _ => a_blk
  let N₀ : NoiseKernel (Query 3) (Answer 3 mode) := memNoise (fun _ => PMF_fin.dirac a_blk)
  have hO_fwd : IsValidOracle mode gFwd3 0 1 O := by
    cases mode <;> intro q <;> dsimp [O, a_blk]
    · rw [(hmin q).1]; exact Finset.mem_singleton_self ∅
    · exact (hmin q).1.symm
  have hO_rev : IsValidOracle mode gRev3 0 1 O := by
    cases mode <;> intro q <;> dsimp [O, a_blk]
    · rw [(hmin q).2]; exact Finset.mem_singleton_self ∅
    · exact (hmin q).2.symm
  have hN1 : ObeysModel1 O 0 N₀ := by
    intro hist q; simp [N₀, memNoise, O, PMF_fin.dirac]
  have hN2 : ObeysModel2Det mode O 0 N₀ :=
    (obeysModel2Det_iff_model1_zero_of_lt_one mode le_rfl zero_lt_one O N₀).mpr hN1
  have hdisj_lit : ∀ out : Output 3, ¬ (LiteralCorrect gFwd3 0 1 out ∧ LiteralCorrect gRev3 0 1 out) := by
    intro out ⟨h1, h2⟩
    rcases h1.mpr ⟨∅, (gFwd3_valid_iff ∅).mpr rfl⟩ with ⟨S₁, hV₁, hout₁⟩
    rcases h2.mpr ⟨{2}, (gRev3_valid_iff {2}).mpr rfl⟩ with ⟨S₂, hV₂, hout₂⟩
    rw [(gFwd3_valid_iff S₁).mp hV₁] at hout₁
    rw [(gRev3_valid_iff S₂).mp hV₂] at hout₂
    rw [hout₁] at hout₂
    have h02 : (∅ : Finset (Fin 3)) = {2} := Option.some.inj hout₂
    exact Finset.notMem_empty 2 (h02.symm ▸ Finset.mem_singleton_self 2)
  have hsum_lit : evalRand π N₀ (LiteralCorrect gFwd3 0 1) + evalRand π N₀ (LiteralCorrect gRev3 0 1) ≤ 1 := by
    have hle := disjoint_evalRand_sum_le_one (Finset.univ : Finset Bool)
      (fun b out => if b then LiteralCorrect gFwd3 0 1 out else LiteralCorrect gRev3 0 1 out)
      (fun b₁ _ b₂ _ hne out ⟨h1, h2⟩ => by
        cases b₁ <;> cases b₂
        · exact hne rfl
        · exact hdisj_lit out ⟨h2, h1⟩
        · exact hdisj_lit out ⟨h1, h2⟩
        · exact hne rfl) π N₀
    simp at hle
    linarith
  have hcor_le_lit : ∀ {m : ℕ} (G : CausalDAG 3 m),
      evalRand π N₀ (Correct G 0 1) ≤ evalRand π N₀ (LiteralCorrect G 0 1) := by
    intro m G
    apply evalRand_mono
    intro out hc
    rcases hc with ⟨hA, hS⟩ | ⟨hnA, _⟩
    · exact ⟨fun _ => hA, fun _ => hS⟩
    · exact ⟨fun ⟨S, hV, _⟩ => absurd ⟨S, hV⟩ hnA, fun hA => absurd hA hnA⟩
  refine ⟨O, N₀, hO_fwd, hO_rev, hN1, hN2, ?_, ?_⟩
  · have h1 := hcor_le_lit gFwd3
    have h2 := hcor_le_lit gRev3
    rw [min_le_iff]
    by_cases h : evalRand π N₀ (Correct gFwd3 0 1) ≤ 1 / 2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rw [min_le_iff]
    by_cases h : evalRand π N₀ (LiteralCorrect gFwd3 0 1) ≤ 1 / 2
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-! ### Proposition E3: Unbounded-`|V|` Noiseless Impossibility -/

private lemma evalProbAt_memNoise_eq {Q Ans Out : Type*} [Fintype Ans]
    (K : Q → PMF_fin Ans) (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, evalProbAt hist P (memNoise K) E = evalProb P (memNoise K) E := by
  induction P with
  | halt out => intro hist; rfl
  | ask q cont ih =>
    intro hist
    unfold evalProb evalProbAt
    apply Finset.sum_congr rfl; intro a _
    congr 1
    rw [ih a ((q, a) :: hist), ih a [(q, a)]]

/-- Prop E3 (finite-`n` exponential bound): Even noiselessly (`ε = δ = 0`), on the Parallel M-Bias
family of size `2^⌊(n-2)/2⌋` (`n ≥ 4`), every budget-`B` protocol obeys `2^⌊(n-2)/2⌋ * (1 - η) ≤ 2^B`. -/
theorem mbias_noiseless_budget_bound (mode : OracleMode) {n : ℕ} (_hn : 4 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {η : ℝ} {B : ℕ}
    (hach : AchievableModel1 mode n X Y 0 η B) :
    ((2 ^ ((n - 2) / 2) : ℕ) : ℝ) * (1 - η) ≤ ((2 ^ B : ℕ) : ℝ) := by
  rcases hach with ⟨π, hπ⟩
  set k := mbiasK n
  let O_of : (Fin k → Bool) → Query n → Answer n mode := fun b q =>
    match mode with
    | .familySet => MinPrimarySets (mbiasDAG hXY b) X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets (mbiasDAG hXY b) X Y q)
  have hO_valid : ∀ b, IsValidOracle mode (mbiasDAG hXY b) X Y (O_of b) := by
    intro b; cases mode <;> intro q
    · exact extractPrimary_valid .familySet (mbiasDAG hXY b) X Y (fun _ => rfl) q
    · rfl
  let N_of : (Fin k → Bool) → NoiseKernel (Query n) (Answer n mode) := fun b =>
    memNoise (fun q => PMF_fin.dirac (O_of b q))
  have hN_obeys : ∀ b, ObeysModel1 (O_of b) 0 (N_of b) := fun b _ q => by
    simp [N_of, memNoise, PMF_fin.dirac]
  have hdisj : ∀ b₁ b₂ : Fin k → Bool, b₁ ≠ b₂ →
      ∀ out, ¬ (Correct (mbiasDAG hXY b₁) X Y out ∧ Correct (mbiasDAG hXY b₂) X Y out) := by
    intro b₁ b₂ hne out ⟨h1, h2⟩
    rcases h1 with ⟨_, S₁, hV₁, hout₁⟩ | ⟨hnA, _⟩
    · rcases h2 with ⟨_, S₂, hV₂, hout₂⟩ | ⟨hnA, _⟩
      · rw [hout₁] at hout₂
        have hS : S₁ = S₂ := Option.some.inj hout₂; subst hS
        apply hne; funext i
        have hiff := (mbiasDAG_valid_recovers_bit hXY b₁ hV₁ i).2.symm.trans
          (mbiasDAG_valid_recovers_bit hXY b₂ hV₂ i).2
        cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
      · exact hnA ⟨mbiasTargetSet hXY b₂, mbiasDAG_target_valid hXY b₂⟩
    · exact hnA ⟨mbiasTargetSet hXY b₁, mbiasDAG_target_valid hXY b₁⟩
  -- Key deterministic counting induction: any tree using at most `d` queries wins on `≤ 2^d` bitstrings!
  have htree_bound : ∀ {d : ℕ} (T : DetProtocol (Query n) (Answer n mode) (Output n)),
      T.UsesAtMost d →
      ∑ b : Fin k → Bool, evalProb T (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤ ((2 ^ d : ℕ) : ℝ) := by
    intro d T
    induction T generalizing d with
    | halt out =>
      intro _
      have hle1 : ∑ b : Fin k → Bool, evalProb (.halt out) (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤ 1 := by
        by_cases hex : ∃ b₀ : Fin k → Bool, Correct (mbiasDAG hXY b₀) X Y out
        · rcases hex with ⟨b₀, hb₀⟩
          rw [Finset.sum_eq_single b₀]
          · simp [evalProb, evalProbAt, hb₀]
          · intro b _ hne
            have hnb : ¬ Correct (mbiasDAG hXY b) X Y out := fun hb => hdisj b b₀ hne out ⟨hb, hb₀⟩
            simp [evalProb, evalProbAt, hnb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push_neg at hex
          have h0 : ∑ b : Fin k → Bool, evalProb (.halt out) (N_of b) (Correct (mbiasDAG hXY b) X Y) = 0 :=
            Finset.sum_eq_zero (fun b _ => by simp [evalProb, evalProbAt, hex b])
          linarith
      have hpow : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
      linarith
    | ask q cont ih =>
      intro hT
      cases d with
      | zero => exact False.elim hT
      | succ d' =>
        -- `O_of b q` takes at most 2 values `v₀, v₁` across all `b`!
        rcases (mbiasDAG_oracle_le_two hXY q).2 with ⟨L₀, L₁, hL⟩
        have htwo : ∃ v₀ v₁ : Answer n mode, ∀ b, O_of b q = v₀ ∨ O_of b q = v₁ := by
          cases mode with
          | familySet => exact ⟨L₀, L₁, hL⟩
          | singleSet =>
            refine ⟨extractPrimary .familySet L₀, extractPrimary .familySet L₁, fun b => ?_⟩
            rcases hL b with h0 | h1
            · exact Or.inl (by dsimp [O_of]; rw [h0])
            · exact Or.inr (by dsimp [O_of]; rw [h1])
        rcases htwo with ⟨v₀, v₁, hv⟩
        have hstep_b : ∀ b : Fin k → Bool,
            evalProb (.ask q cont) (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤
            evalProb (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y) +
            evalProb (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
          intro b
          have heq : evalProb (.ask q cont) (N_of b) (Correct (mbiasDAG hXY b) X Y) =
              evalProb (cont (O_of b q)) (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
            conv_lhs => unfold evalProb evalProbAt
            rw [Finset.sum_eq_single (O_of b q)]
            · simp only [N_of, memNoise, PMF_fin.dirac, ite_true, one_mul]
              exact evalProbAt_memNoise_eq (fun q => PMF_fin.dirac (O_of b q))
                (cont (O_of b q)) (Correct (mbiasDAG hXY b) X Y) _
            · intro a _ hne; simp [N_of, memNoise, PMF_fin.dirac, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [heq]
          rcases hv b with h0 | h1
          · rw [h0]; linarith [evalProb_nonneg (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y)]
          · rw [h1]; linarith [evalProb_nonneg (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y)]
        calc ∑ b : Fin k → Bool, evalProb (.ask q cont) (N_of b) (Correct (mbiasDAG hXY b) X Y)
            ≤ ∑ b : Fin k → Bool, (evalProb (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y) +
                evalProb (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y)) :=
              Finset.sum_le_sum (fun b _ => hstep_b b)
          _ = (∑ b, evalProb (cont v₀) (N_of b) (Correct (mbiasDAG hXY b) X Y)) +
              (∑ b, evalProb (cont v₁) (N_of b) (Correct (mbiasDAG hXY b) X Y)) :=
              Finset.sum_add_distrib
          _ ≤ ((2 ^ d' : ℕ) : ℝ) + ((2 ^ d' : ℕ) : ℝ) := add_le_add (ih v₀ (hT v₀)) (ih v₁ (hT v₁))
          _ = ((2 ^ (d' + 1) : ℕ) : ℝ) := by push_cast [pow_succ]; ring
  have hsum_rand : ∑ b : Fin k → Bool, evalRand π (N_of b) (Correct (mbiasDAG hXY b) X Y) ≤ ((2 ^ B : ℕ) : ℝ) := by
    unfold evalRand
    rw [Finset.sum_comm]
    calc ∑ i : Fin π.numCoins, ∑ b : Fin k → Bool,
            π.weights.prob i * evalProb (π.tree i) (N_of b) (Correct (mbiasDAG hXY b) X Y)
        = ∑ i : Fin π.numCoins, π.weights.prob i *
            ∑ b : Fin k → Bool, evalProb (π.tree i) (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
          apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
      _ ≤ ∑ i : Fin π.numCoins, π.weights.prob i * ((2 ^ B : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (htree_bound (π.tree i) (π.hBudget i)) (π.weights.nonneg i))
      _ = ((2 ^ B : ℕ) : ℝ) := by rw [← Finset.sum_mul, π.weights.sum_eq_one, one_mul]
  have hwin_sum : ((2 ^ k : ℕ) : ℝ) * (1 - η) ≤
      ∑ b : Fin k → Bool, evalRand π (N_of b) (Correct (mbiasDAG hXY b) X Y) := by
    have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      simp [Fintype.card_bool, Fintype.card_fin]
    calc ((2 ^ k : ℕ) : ℝ) * (1 - η)
        = ∑ _b : Fin k → Bool, (1 - η) := by simp [hcard]; ring
      _ ≤ ∑ b : Fin k → Bool, evalRand π (N_of b) (Correct (mbiasDAG hXY b) X Y) :=
          Finset.sum_le_sum (fun b _ => hπ (3 * k) (mbiasDAG hXY b) (mbiasDAG_no_Y_to_X hXY b)
            (O_of b) (hO_valid b) (N_of b) (hN_obeys b))
  exact le_trans hwin_sum hsum_rand

/-- Prop E3 (corollary): No fixed finite budget `B` can achieve any `η < 1` uniformly over all
observed graph sizes `n = |V|`, even noiselessly (`ε = δ = 0`). -/
theorem unbounded_V_noiseless_impossibility (mode : OracleMode) (B : ℕ) {η : ℝ} (hη : η < 1) :
    ∃ (n : ℕ) (_ : 4 ≤ n) (X Y : Fin n) (_ : X ≠ Y),
      ¬ AchievableModel1 mode n X Y 0 η B := by
  have h1η : 0 < 1 - η := by linarith
  rcases exists_nat_gt ((2 ^ B : ℕ) / (1 - η)) with ⟨m, hm⟩
  set k := max 1 m
  set n := 2 * k + 2
  have hn4 : 4 ≤ n := by omega
  let X : Fin n := ⟨0, by omega⟩
  let Y : Fin n := ⟨1, by omega⟩
  have hXY : X ≠ Y := by intro h; have := congrArg Fin.val h; simp [X, Y] at this
  refine ⟨n, hn4, X, Y, hXY, fun hach => ?_⟩
  have hbd := mbias_noiseless_budget_bound mode hn4 hXY hach
  have hk_eq : (n - 2) / 2 = k := by omega
  rw [hk_eq] at hbd
  have hmk : (m : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    have hnat : m < 2 ^ k := lt_of_le_of_lt (le_max_right 1 m) (Nat.lt_two_pow_self)
    exact_mod_cast hnat
  have hgt : ((2 ^ B : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) * (1 - η) := by
    have h1 : ((2 ^ B : ℕ) : ℝ) / (1 - η) < ((2 ^ k : ℕ) : ℝ) := lt_trans hm hmk
    exact (div_lt_iff₀ h1η).mp h1
  linarith

/-! ### Propositions E4a, E4b, E4c: Formal Refutations of Guo & Zhao (2026) Def. 7 & Eq. (5) -/

/-- Literal Guo & Zhao (2026) Def. 7 primary-set admissibility (forbids `de(A) ∪ de(B)` instead of `de(X) ∪ de(Y)`). -/
def IsLiteralDef7Blocker {n m : ℕ} (G : CausalDAG n m) (q : Query n) (C : Finset (Fin n)) : Prop :=
  Disjoint C (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY G q.pair.fst q.pair.snd))) ∧
  ¬ HasConfoundingArc G q.pair.fst q.pair.snd (q.cond ∪ C)

/-- `scout.py` buggy admissibility (forbids both `de(X, Y)` and `de(A, B)`). -/
def IsScoutBuggyBlocker {n m : ℕ} (G : CausalDAG n m) (X Y : Fin n) (q : Query n) (C : Finset (Fin n)) : Prop :=
  Disjoint C (insert q.pair.fst (insert q.pair.snd (q.cond ∪ descXY G X Y ∪ descXY G q.pair.fst q.pair.snd))) ∧
  ¬ HasConfoundingArc G q.pair.fst q.pair.snd (q.cond ∪ C)

/-- Minimal 4-vertex counterexample `G_desc4` (`X=0, Y=1, A=2, W=3`, `U_0=0, U_1=1`) for Prop E4a. -/
def gDesc4 : CausalDAG 4 2 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
    | Sum.inr lu, Sum.inl v =>
        (lu = 1 ∧ (v = 0 ∨ v = 2)) ∨ (lu = 0 ∧ (v = 2 ∨ v = 3))
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = 2 then 1 else if v = 3 then 2 else if v = 0 then 3 else 4
  acyclic := by
    intro a b hab
    cases a with
    | inr lu =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Prop E4a: `G_desc4` has `X → Y`, unique valid adjustment set `{A, W} = {2, 3}`, yet on query
`(A, Y; {X})` both literal Guo–Zhao Def. 7 and `scout.py` declare NO admissible blocker exists
(because `W ∈ de(A)`), whereas the repaired `(X, Y)`-admissible oracle uniquely returns `{W} = {3}`. -/
theorem guo_zhao_def7_completeness_refutation_Gdesc4 :
    let qAY : Query 4 := ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩
    (¬ Reaches gDesc4.edge (Sum.inl 1) (Sum.inl 0)) ∧
    (∀ S : Finset (Fin 4), IsValidAdjSet gDesc4 0 1 S ↔ S = {2, 3}) ∧
    (∀ C : Finset (Fin 4), ¬ IsLiteralDef7Blocker gDesc4 qAY C) ∧
    (∀ C : Finset (Fin 4), ¬ IsScoutBuggyBlocker gDesc4 0 1 qAY C) ∧
    (MinPrimarySets gDesc4 0 1 qAY = {{3}}) := by
  intro qAY
  have hnoYX : ¬ Reaches gDesc4.edge (Sum.inl 1) (Sum.inl 0) := by
    intro h; have hle := reaches_topo_le gDesc4.acyclic h; simp [gDesc4] at hle
  have hdesc01 : ∀ v : Fin 4, v ∈ descXY gDesc4 0 1 ↔ v = 0 ∨ v = 1 := by
    intro v; rw [mem_descXY]; constructor
    · rintro (h | h) <;>
      · have hle := reaches_topo_le gDesc4.acyclic h
        rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [gDesc4] at hle ⊢
    · rintro (rfl | rfl)
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
  have hvalid : ∀ S : Finset (Fin 4), IsValidAdjSet gDesc4 0 1 S ↔ S = {2, 3} := by
    intro S
    constructor
    · intro hS
      have h2in : (2 : Fin 4) ∈ S := by
        by_contra h2not
        have e1 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 0) := ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
        have e2 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 2) := ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
        have e3 : pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inl 1) :=
          ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        let w : DAGWalk (pbdRel gDesc4 0 1) (Sum.inl 0) (Sum.inl 1) :=
          .cons (Or.inr e1) (.cons (Or.inl e2) (.cons (Or.inl e3) .nil))
        have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
        have hopen : IsAncOpen (pbdRel gDesc4 0 1) (obsSet S) w := by
          dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
          have hnc1 : ¬ (pbdRel gDesc4 0 1 (Sum.inl 0) (Sum.inr 1) ∧ pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inr 1)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
          have hnc2 : ¬ (pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 2) ∧ pbdRel gDesc4 0 1 (Sum.inl 1) (Sum.inl 2)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.2
          rw [if_neg hnc1, if_neg hnc2]
          exact ⟨inr_not_mem_obsSet, by simp [obsSet, h2not], trivial⟩
        exact hS.2.2.2 w hsimp hopen
      have h3in : (3 : Fin 4) ∈ S := by
        by_contra h3not
        have e1 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 0) := ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
        have e2 : pbdRel gDesc4 0 1 (Sum.inr 1) (Sum.inl 2) := ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
        have e3 : pbdRel gDesc4 0 1 (Sum.inr 0) (Sum.inl 2) := ⟨Or.inr ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
        have e4 : pbdRel gDesc4 0 1 (Sum.inr 0) (Sum.inl 3) := ⟨Or.inr ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
        have e5 : pbdRel gDesc4 0 1 (Sum.inl 3) (Sum.inl 1) :=
          ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        let w : DAGWalk (pbdRel gDesc4 0 1) (Sum.inl 0) (Sum.inl 1) :=
          .cons (Or.inr e1) (.cons (Or.inl e2) (.cons (Or.inr e3) (.cons (Or.inl e4) (.cons (Or.inl e5) .nil))))
        have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
        have hopen : IsAncOpen (pbdRel gDesc4 0 1) (obsSet S) w := by
          dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
          have hnc1 : ¬ (pbdRel gDesc4 0 1 (Sum.inl 0) (Sum.inr 1) ∧ pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inr 1)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
          have hnc3 : ¬ (pbdRel gDesc4 0 1 (Sum.inl 2) (Sum.inr 0) ∧ pbdRel gDesc4 0 1 (Sum.inl 3) (Sum.inr 0)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.1
          have hnc4 : ¬ (pbdRel gDesc4 0 1 (Sum.inr 0) (Sum.inl 3) ∧ pbdRel gDesc4 0 1 (Sum.inl 1) (Sum.inl 3)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e5 hc.2
          rw [if_neg hnc1, if_pos ⟨e2, e3⟩, if_neg hnc3, if_neg hnc4]
          exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr h2in), inr_not_mem_obsSet,
            by simp [obsSet, h3not], trivial⟩
        exact hS.2.2.2 w hsimp hopen
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv; rcases fin4_cases v with rfl | rfl | rfl | rfl
        · exact absurd hv hS.1
        · exact absurd hv hS.2.1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> [exact h2in; exact h3in]
    · rintro rfl
      have hndesc : ∀ v ∈ ({2, 3} : Finset (Fin 4)), v ∉ descXY gDesc4 0 1 := by
        intro v hv hdv; rw [hdesc01] at hdv; rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp at hv hdv
      rw [district_criterion gDesc4 (by decide) hnoYX hndesc]
      -- `Y = 1` has no incident district edge in `D({2, 3})` because `Sbar = Finset.univ` and no latent points to `1`!
      have hnoY : ∀ u : Fin 4, ¬ DistrictEdge gDesc4 0 1 {2, 3} u 1 := by
        intro u hde
        rcases confoundingArc_exists_branch_peak gDesc4 hde.2.2.1 hde.2.2.2 with
          ⟨c, a₁, b₁, hc_av, _, hcb, _, _, hb_path⟩
        have huniv : insert u (insert (1 : Fin 4) (((insert 0 (insert 1 ({2, 3} : Finset (Fin 4)))).erase u).erase 1)) = Finset.univ := by
          ext z; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rcases fin4_cases z with rfl | rfl | rfl | rfl <;> decide
        rw [huniv] at hc_av hb_path
        cases c with
        | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
        | inr lu =>
          cases b₁ with
          | inr _ => exact False.elim hcb
          | inl vb =>
            have hvb1 : vb = 1 := by
              rcases hb_path with h | hdp
              · exact Sum.inl.inj h
              · exact absurd (mem_obsSet.mpr (Finset.mem_univ vb)) hdp.choose_spec.2.2.1
            subst vb
            rcases hcb with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> exact absurd h (by decide)
      intro hreach
      rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, hde⟩
      · exact absurd heq (by decide)
      · exact hnoY u hde
  -- Confounding arc on `(1, 2; T)` holds iff `0 ∉ T ∨ 3 ∉ T`
  have harc_U0 : ∀ T : Finset (Fin 4), (3 : Fin 4) ∉ T → HasConfoundingArc gDesc4 1 2 T := by
    intro T h3T
    have e1 : gDesc4.edge (Sum.inr 0) (Sum.inl 2) := Or.inr ⟨rfl, Or.inl rfl⟩
    have e2 : gDesc4.edge (Sum.inr 0) (Sum.inl 3) := Or.inr ⟨rfl, Or.inr rfl⟩
    have e3 : gDesc4.edge (Sum.inl 3) (Sum.inl 1) := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have h3av : (Sum.inl 3 : Fin 4 ⊕ Fin 2) ∉ obsSet (insert 1 (insert 2 T)) := by
      simp [obsSet, h3T]
    exact ⟨Sum.inr 0,
      ⟨.cons (Or.inl e2) (.cons (Or.inl e3) .nil), Nat.succ_pos _, ⟨e2, e3, trivial⟩,
        inr_not_mem_obsSet, ⟨h3av, trivial⟩⟩,
      ⟨.cons (Or.inl e1) .nil, Nat.succ_pos 0, ⟨e1, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  have hno_arc_03 : ¬ HasConfoundingArc gDesc4 1 2 {0, 3} := by
    rintro ⟨c', ⟨w₁, _, hf₁, hc'av, hi₁⟩, _⟩
    have huniv : insert (1 : Fin 4) (insert 2 ({0, 3} : Finset (Fin 4))) = Finset.univ := by decide
    rw [huniv] at hc'av hi₁
    cases c' with
    | inl cv => exact hc'av (mem_obsSet.mpr (Finset.mem_univ cv))
    | inr lu' =>
      cases w₁ with
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hf₁.1
        | inl mv =>
          cases rest with
          | nil => rcases hf₁.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> exact absurd h (by decide)
          | cons _ _ => exact hi₁.1 (mem_obsSet.mpr (Finset.mem_univ mv))
  have h3_in_desc12 : (3 : Fin 4) ∈ descXY gDesc4 1 2 :=
    (mem_descXY gDesc4 1 2 (v := 3)).mpr (Or.inr (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hno_lit : ∀ C : Finset (Fin 4), ¬ IsLiteralDef7Blocker gDesc4 qAY C := by
    intro C ⟨hdisj, hno⟩
    have h3notC : (3 : Fin 4) ∉ C := fun h => Finset.disjoint_left.mp hdisj h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h3_in_desc12)))
    exact hno (harc_U0 ({0} ∪ C) (by simp [h3notC]))
  have hno_scout : ∀ C : Finset (Fin 4), ¬ IsScoutBuggyBlocker gDesc4 0 1 qAY C := by
    intro C ⟨hdisj, hno⟩
    have h3notC : (3 : Fin 4) ∉ C := fun h => Finset.disjoint_left.mp hdisj h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h3_in_desc12)))
    exact hno (harc_U0 ({0} ∪ C) (by simp [h3notC]))
  have hrep : MinPrimarySets gDesc4 0 1 qAY = {{3}} := by
    have h3adm : IsAdmissibleBlocker gDesc4 0 1 qAY {3} := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_singleton_left]
        simp only [qAY, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, hdesc01]
        decide
      · simpa [qAY, show ({0} ∪ {3} : Finset (Fin 4)) = {0, 3} by decide] using hno_arc_03
    ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdisj, hno⟩, hmin⟩
      have h3C : (3 : Fin 4) ∈ C := by
        by_contra h3nC
        exact hno (harc_U0 ({0} ∪ C) (by simp [h3nC]))
      by_contra hne
      exact hmin {3} (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h3C, Ne.symm hne⟩) h3adm
    · rintro rfl
      refine ⟨h3adm, fun C' hss ⟨_, hno'⟩ => ?_⟩
      have h3nC' : (3 : Fin 4) ∉ C' := by
        intro h; exact hss.2 (Finset.singleton_subset_iff.mpr h)
      exact hno' (harc_U0 ({0} ∪ C') (by simp [h3nC']))
  exact ⟨hnoYX, hvalid, hno_lit, hno_scout, hrep⟩

/-- 4-vertex mediator counterexample `G_med` (`X=0, Y=1, Z=2, M=3`, `U_1=0, U_2=1`) for Prop E4b. -/
def gMed4 : CausalDAG 4 2 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 1)
    | Sum.inr lu, Sum.inl v => (lu = 0 ∧ (v = 0 ∨ v = 2)) ∨ (lu = 1 ∧ (v = 2 ∨ v = 3))
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = 0 then 1 else if v = 2 then 2 else if v = 3 then 3 else 4
  acyclic := by
    intro a b hab
    cases a with
    | inr lu =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Prop E4b: `G_med` has `X → M → Y` and NO valid adjustment set (`A(G_med) = ∅`), yet literal
Guo–Zhao Def. 7 allows mediator `M = 3 ∉ de(Z) ∪ de(Y)` to block `(Z, Y; {X})`, breaking soundness. -/
theorem guo_zhao_def7_soundness_refutation_Gmed :
    let qZY : Query 4 := ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩
    (¬ Reaches gMed4.edge (Sum.inl 1) (Sum.inl 0)) ∧
    (¬ ∃ S : Finset (Fin 4), IsValidAdjSet gMed4 0 1 S) ∧
    (IsLiteralDef7Blocker gMed4 qZY {3}) ∧
    (¬ IsAdmissibleBlocker gMed4 0 1 qZY {3}) := by
  intro qZY
  have hnoYX : ¬ Reaches gMed4.edge (Sum.inl 1) (Sum.inl 0) := by
    intro h; have hle := reaches_topo_le gMed4.acyclic h; simp [gMed4] at hle
  have h3forb : (Sum.inl 3 : Fin 4 ⊕ Fin 2) ∈ forb gMed4 0 1 :=
    ⟨Sum.inl 3, ⟨by decide, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩),
      Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, Relation.ReflTransGen.refl⟩
  have hnoAdj : ¬ ∃ S : Finset (Fin 4), IsValidAdjSet gMed4 0 1 S := by
    rintro ⟨S, hS⟩
    have h3notS : (3 : Fin 4) ∉ S := fun h => hS.2.2.1 3 h h3forb
    have h2inS : (2 : Fin 4) ∈ S := by
      by_contra h2notS
      have e1 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 0) := ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
      have e2 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 2) := ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
      have e3 : pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inl 1) :=
        ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
      let w : DAGWalk (pbdRel gMed4 0 1) (Sum.inl 0) (Sum.inl 1) :=
        .cons (Or.inr e1) (.cons (Or.inl e2) (.cons (Or.inl e3) .nil))
      have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
      have hopen : IsAncOpen (pbdRel gMed4 0 1) (obsSet S) w := by
        dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
        have hnc1 : ¬ (pbdRel gMed4 0 1 (Sum.inl 0) (Sum.inr 0) ∧ pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inr 0)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
        have hnc2 : ¬ (pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 2) ∧ pbdRel gMed4 0 1 (Sum.inl 1) (Sum.inl 2)) :=
          fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.2
        rw [if_neg hnc1, if_neg hnc2]
        exact ⟨inr_not_mem_obsSet, by simp [obsSet, h2notS], trivial⟩
      exact hS.2.2.2 w hsimp hopen
    have e1 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 0) := ⟨Or.inl ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have e2 : pbdRel gMed4 0 1 (Sum.inr 0) (Sum.inl 2) := ⟨Or.inl ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have e3 : pbdRel gMed4 0 1 (Sum.inr 1) (Sum.inl 2) := ⟨Or.inr ⟨rfl, Or.inl rfl⟩, fun h => by cases h.1⟩
    have e4 : pbdRel gMed4 0 1 (Sum.inr 1) (Sum.inl 3) := ⟨Or.inr ⟨rfl, Or.inr rfl⟩, fun h => by cases h.1⟩
    have e5 : pbdRel gMed4 0 1 (Sum.inl 3) (Sum.inl 1) :=
      ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
    let w : DAGWalk (pbdRel gMed4 0 1) (Sum.inl 0) (Sum.inl 1) :=
      .cons (Or.inr e1) (.cons (Or.inl e2) (.cons (Or.inr e3) (.cons (Or.inl e4) (.cons (Or.inl e5) .nil))))
    have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
    have hopen : IsAncOpen (pbdRel gMed4 0 1) (obsSet S) w := by
      dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
      have hnc1 : ¬ (pbdRel gMed4 0 1 (Sum.inl 0) (Sum.inr 0) ∧ pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inr 0)) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
      have hnc3 : ¬ (pbdRel gMed4 0 1 (Sum.inl 2) (Sum.inr 1) ∧ pbdRel gMed4 0 1 (Sum.inl 3) (Sum.inr 1)) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e3 hc.1
      have hnc4 : ¬ (pbdRel gMed4 0 1 (Sum.inr 1) (Sum.inl 3) ∧ pbdRel gMed4 0 1 (Sum.inl 1) (Sum.inl 3)) :=
        fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e5 hc.2
      rw [if_neg hnc1, if_pos ⟨e2, e3⟩, if_neg hnc3, if_neg hnc4]
      exact ⟨inr_not_mem_obsSet, subset_an _ _ (mem_obsSet.mpr h2inS), inr_not_mem_obsSet,
        by simp [obsSet, h3notS], trivial⟩
    exact hS.2.2.2 w hsimp hopen
  have h3_not_desc12 : (3 : Fin 4) ∉ descXY gMed4 1 2 := by
    rw [mem_descXY]; rintro (h | h)
    · have hle := reaches_topo_le gMed4.acyclic h; simp [gMed4] at hle
    · rcases Relation.ReflTransGen.cases_head h with heq | ⟨w, hst, hrest⟩
      · exact absurd (Sum.inl.inj heq) (by decide)
      · cases w with
        | inr _ => exact False.elim hst
        | inl wv =>
          rcases hst with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact absurd h2 (by decide)
          · exact absurd h2 (by decide)
          · have hle := reaches_topo_le gMed4.acyclic hrest; simp [gMed4] at hle
  have hno_arc_03 : ¬ HasConfoundingArc gMed4 1 2 ({0} ∪ {3}) := by
    rintro ⟨c, ⟨w₁, _, hf₁, hc_av, hi₁⟩, _⟩
    have huniv : insert (1 : Fin 4) (insert 2 ({0} ∪ {3} : Finset (Fin 4))) = Finset.univ := by decide
    rw [huniv] at hc_av hi₁
    cases c with
    | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
    | inr lu =>
      cases w₁ with
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hf₁.1
        | inl mv =>
          cases rest with
          | nil => rcases hf₁.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> exact absurd h (by decide)
          | cons _ _ => exact hi₁.1 (mem_obsSet.mpr (Finset.mem_univ mv))
  have hlit_ok : IsLiteralDef7Blocker gMed4 qZY {3} := by
    refine ⟨?_, hno_arc_03⟩
    rw [Finset.disjoint_singleton_left]
    simp only [qZY, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, h3_not_desc12, or_false]
    decide
  have hrep_bad : ¬ IsAdmissibleBlocker gMed4 0 1 qZY {3} := by
    intro ⟨hdisj, _⟩
    have h3d : (3 : Fin 4) ∈ descXY gMed4 0 1 :=
      (mem_descXY gMed4 0 1 (v := 3)).mpr (Or.inl (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)))
    exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 3)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h3d)))
  exact ⟨hnoYX, hnoAdj, hlit_ok, hrep_bad⟩

/-- 3-vertex conditioning-drop counterexample `G_drop` (`X=0, Y=1, Z_1=2`, `U_1=0`) for Prop E4c. -/
def gDrop3 : CausalDAG 3 1 where
  edge := fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1)
    | Sum.inr _, Sum.inl v => v = 0 ∨ v = 2
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = 2 then 1 else if v = 0 then 2 else 3
  acyclic := by
    intro a b hab
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with rfl | rfl <;> (dsimp; decide)
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp; decide)

/-- Prop E4c: `G_drop` has `X → Y` and unique valid adjustment set `{Z_1} = {2}`, yet dropping `{X, Y}`
from conditioning on `(Z_1, Y)` (querying `(Z_1, Y; ∅)`) yields `L* = ∅` (unblockable via `U_1 → X → Y`),
whereas retaining `{X}` (`(Z_1, Y; {X})`) yields `L* = {∅}`. -/
theorem guo_zhao_eq5_completeness_refutation_Gdrop :
    let qDrop : Query 3 := ⟨⟨1, 2, by decide⟩, ∅, by decide, by decide⟩
    let qKeep : Query 3 := ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩
    (¬ Reaches gDrop3.edge (Sum.inl 1) (Sum.inl 0)) ∧
    (∀ S : Finset (Fin 3), IsValidAdjSet gDrop3 0 1 S ↔ S = {2}) ∧
    (MinPrimarySets gDrop3 0 1 qDrop = ∅) ∧
    (MinPrimarySets gDrop3 0 1 qKeep = {∅}) := by
  intro qDrop qKeep
  have hnoYX : ¬ Reaches gDrop3.edge (Sum.inl 1) (Sum.inl 0) := by
    intro h; have hle := reaches_topo_le gDrop3.acyclic h; simp [gDrop3] at hle
  have hdesc01 : ∀ v : Fin 3, v ∈ descXY gDrop3 0 1 ↔ v = 0 ∨ v = 1 := by
    intro v; rw [mem_descXY]; constructor
    · rintro (h | h) <;>
      · have hle := reaches_topo_le gDrop3.acyclic h
        rcases fin3_cases v with rfl | rfl | rfl <;> simp [gDrop3] at hle ⊢
    · rintro (rfl | rfl)
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
  have hvalid : ∀ S : Finset (Fin 3), IsValidAdjSet gDrop3 0 1 S ↔ S = {2} := by
    intro S
    constructor
    · intro hS
      have h2in : (2 : Fin 3) ∈ S := by
        by_contra h2nS
        have e1 : pbdRel gDrop3 0 1 (Sum.inl 2) (Sum.inl 0) :=
          ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        have e2 : pbdRel gDrop3 0 1 (Sum.inl 2) (Sum.inl 1) :=
          ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => absurd (Sum.inl.inj h.1) (by decide)⟩
        let w : DAGWalk (pbdRel gDrop3 0 1) (Sum.inl 0) (Sum.inl 1) :=
          .cons (Or.inr e1) (.cons (Or.inl e2) .nil)
        have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support]
        have hopen : IsAncOpen (pbdRel gDrop3 0 1) (obsSet S) w := by
          dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
          have hnc : ¬ (pbdRel gDrop3 0 1 (Sum.inl 0) (Sum.inl 2) ∧ pbdRel gDrop3 0 1 (Sum.inl 1) (Sum.inl 2)) :=
            fun hc => acyclic_asymm (pbdRel_acyclic _ 0 1) e1 hc.1
          rw [if_neg hnc]; exact ⟨by simp [obsSet, h2nS], trivial⟩
        exact hS.2.2.2 w hsimp hopen
      ext v; rw [Finset.mem_singleton]; constructor
      · intro hv; rcases fin3_cases v with rfl | rfl | rfl
        · exact absurd hv hS.1
        · exact absurd hv hS.2.1
        · rfl
      · rintro rfl; exact h2in
    · rintro rfl
      have hndesc : ∀ v ∈ ({2} : Finset (Fin 3)), v ∉ descXY gDrop3 0 1 := by
        intro v hv hdv; rw [hdesc01] at hdv; rcases fin3_cases v with rfl | rfl | rfl <;> simp at hv hdv
      rw [district_criterion gDrop3 (by decide) hnoYX hndesc]
      have hnoY : ∀ u : Fin 3, ¬ DistrictEdge gDrop3 0 1 {2} u 1 := by
        intro u hde
        rcases hde.2.2.2 with ⟨c, _, ⟨w₂, _, hf₂, hc_av, hi₂⟩⟩
        have huniv : insert u (insert (1 : Fin 3) (((insert 0 (insert 1 ({2} : Finset (Fin 3)))).erase u).erase 1)) = Finset.univ := by
          ext z; rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases z with rfl | rfl | rfl <;> decide
        rw [huniv] at hc_av hi₂
        cases c with
        | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
        | inr lu =>
          cases w₂ with
          | @cons _ mid _ _ rest =>
            cases mid with
            | inr _ => exact False.elim hf₂.1
            | inl mv =>
              cases rest with
              | nil => rcases hf₂.1 with h | h <;> exact absurd h (by decide)
              | cons _ _ => exact hi₂.1 (mem_obsSet.mpr (Finset.mem_univ mv))
      intro hreach
      rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, hde⟩
      · exact absurd heq (by decide)
      · exact hnoY u hde
  have hdrop_empty : MinPrimarySets gDrop3 0 1 qDrop = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro C hC
    have hblk := ((mem_minPrimarySets gDrop3 0 1).mp hC).1
    have h0nC : (0 : Fin 3) ∉ C := fun h => Finset.disjoint_left.mp hblk.1 h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hdesc01 0).mpr (Or.inl rfl)))))
    apply hblk.2
    have e1 : gDrop3.edge (Sum.inr 0) (Sum.inl 0) := Or.inl rfl
    have e2 : gDrop3.edge (Sum.inl 0) (Sum.inl 1) := Or.inl ⟨rfl, rfl⟩
    have e3 : gDrop3.edge (Sum.inr 0) (Sum.inl 2) := Or.inr rfl
    have h0av : (Sum.inl 0 : Fin 3 ⊕ Fin 1) ∉ obsSet (insert 1 (insert 2 (∅ ∪ C))) := by
      simp [obsSet, h0nC]
    exact ⟨Sum.inr 0,
      ⟨.cons (Or.inl e1) (.cons (Or.inl e2) .nil), Nat.succ_pos _, ⟨e1, e2, trivial⟩,
        inr_not_mem_obsSet, ⟨h0av, trivial⟩⟩,
      ⟨.cons (Or.inl e3) .nil, Nat.succ_pos 0, ⟨e3, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  have hkeep_ok : MinPrimarySets gDrop3 0 1 qKeep = {∅} := by
    have hnoarc : ¬ HasConfoundingArc gDrop3 1 2 ({0} ∪ ∅) := by
      rintro ⟨c, ⟨w₁, _, hf₁, hc_av, hi₁⟩, _⟩
      have huniv : insert (1 : Fin 3) (insert 2 ({0} ∪ ∅ : Finset (Fin 3))) = Finset.univ := by decide
      rw [huniv] at hc_av hi₁
      cases c with
      | inl cv => exact hc_av (mem_obsSet.mpr (Finset.mem_univ cv))
      | inr lu =>
        cases w₁ with
        | @cons _ mid _ _ rest =>
          cases mid with
          | inr _ => exact False.elim hf₁.1
          | inl mv =>
            cases rest with
            | nil => rcases hf₁.1 with h | h <;> exact absurd h (by decide)
            | cons _ _ => exact hi₁.1 (mem_obsSet.mpr (Finset.mem_univ mv))
    have h0adm : IsAdmissibleBlocker gDrop3 0 1 qKeep ∅ := ⟨Finset.disjoint_empty_left _, hnoarc⟩
    ext C; rw [mem_minPrimarySets, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmin⟩; by_contra hne
      exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0adm
    · rintro rfl; exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩
  exact ⟨hnoYX, hvalid, hdrop_empty, hkeep_ok⟩

end FormalRefutations

end SolveAll.RobustConfounderSelectionElicitation

/-!
## Section 7: Unified Main Characterization Theorem (`SolveAll.RobustConfounderSelectionElicitation`)
-/

open SolveAll.RobustConfounderSelectionElicitation in
/-- **Main Unified Characterization Theorem (`SolveAll.RobustConfounderSelectionElicitation`):**
Complete necessary-and-sufficient characterization of robust confounder selection under imperfect
primary-set elicitation across Noise Models (i), (ii-det), and (ii-prob), both oracle interpretations
(`OracleMode.singleSet` / Interp. A and `OracleMode.familySet` / Interp. B), all finite observed
sizes `n = |V| ≥ 2` and arbitrary latent sizes `m : ℕ` under causal-direction admissibility `Y ≁ X`,
together with exact quantitative upper/lower query-complexity bounds, the sharp `n = 2` Interp. A
split, the 0-query guessing threshold, and formal refutations of verbatim specification ambiguities
and Guo & Zhao (2026) Def. 7 / Eq. (5) bugs (Props E1–E4c). -/
theorem SolveAll.RobustConfounderSelectionElicitation :
    -- (1) Model (i) sharp threshold for `η ∈ (0, 1/2)`: achievable iff `ε < 1/2`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε η : ℝ} (_ : 0 ≤ ε) (_ : 0 < η) (_ : η < 1 / 2),
      (∃ B : ℕ, AchievableModel1 mode n X Y ε η B) ↔ ε < 1 / 2) ∧
    -- (2) Model (i) exact-correctness threshold (`η = 0`): achievable iff `ε = 0`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε : ℝ} (_ : 0 ≤ ε) (_ : ε < 1),
      (∃ B : ℕ, AchievableModel1 mode n X Y ε 0 B) ↔ ε = 0) ∧
    -- (3) Model (i) quantitative query-complexity sandwich (constructive upper bound + adaptive Ω(n²) TV & KL lower bounds)
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε η : ℝ} (_ : 0 ≤ ε) (_ : ε < 1 / 2) (_ : 0 ≤ η) (_ : η < 1 / 2),
      ((ε = 0 ∨ 0 < η) → AchievableModel1 mode n X Y ε η (upperBudget n ε η)) ∧
      (∀ B : ℕ, AchievableModel1 mode n X Y ε η B →
        ((bridgeMult n : ℝ) * (1 - 2 * η) ≤ (1 - 2 * ε) * (B : ℝ)) ∧
        (0 < ε → 0 < η → (bridgeMult n : ℝ) * dKL η ≤ dKL ε * (B : ℝ)))) ∧
    -- (4) Model (i) high-noise barrier (`ε ≥ 1/2`): `η ≥ 1/2` for all `n ≥ 2`, and `η ≥ 1 - 2^(-⌊(n-2)/2⌋)` for `n ≥ 4`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {ε η : ℝ} (_ : 1 / 2 ≤ ε) {B : ℕ},
      AchievableModel1 mode n X Y ε η B →
        1 / 2 ≤ η ∧ (4 ≤ n → 1 - ((2 ^ ((n - 2) / 2) : ℕ) : ℝ)⁻¹ ≤ η)) ∧
    -- (5) Model (ii-det) sharp threshold & collapse (`n ≥ 3` or Interp. B): achievable iff `δ < 1`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) (_ : 3 ≤ n ∨ mode = .familySet)
        {X Y : Fin n} (_ : X ≠ Y) {δ η : ℝ} (_ : 0 ≤ δ) (_ : 0 ≤ η) (_ : η < 1 / 2),
      ((∃ B : ℕ, AchievableModel2Det mode n X Y δ η B) ↔ δ < 1) ∧
      (δ < 1 → ∀ B : ℕ, AchievableModel2Det mode n X Y δ η B ↔ AchievableModel1 mode n X Y 0 η B)) ∧
    -- (6) Model (ii-prob) sharp threshold & collapse (`n ≥ 3` or Interp. B):
    --     for `η ∈ (0, 1/2)`: achievable iff `δ < 1 ∧ ε < 1/2`; for `η = 0`: iff `δ < 1 ∧ ε = 0`
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) (_ : 3 ≤ n ∨ mode = .familySet)
        {X Y : Fin n} (_ : X ≠ Y) {δ ε η : ℝ} (_ : 0 ≤ δ) (_ : 0 ≤ ε) (_ : 0 ≤ η) (_ : η < 1 / 2),
      (0 < η → ((∃ B : ℕ, AchievableModel2Prob mode n X Y δ ε η B) ↔ δ < 1 ∧ ε < 1 / 2)) ∧
      (ε < 1 → ((∃ B : ℕ, AchievableModel2Prob mode n X Y δ ε 0 B) ↔ δ < 1 ∧ ε = 0)) ∧
      (δ < 1 → ∀ B : ℕ, AchievableModel2Prob mode n X Y δ ε η B ↔ AchievableModel1 mode n X Y ε η B)) ∧
    -- (7) Quantitative `δ ≥ 1` Model (ii-det)/(ii-prob) barriers & sharp `n = 2` Interp. A split
    ((∀ {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y) {δ η : ℝ} (_ : 1 ≤ δ) {B : ℕ},
        AchievableModel2Det .familySet n X Y δ η B → 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η) ∧
     (∀ {n : ℕ} (_ : 3 ≤ n) {X Y : Fin n} (_ : X ≠ Y) {δ η : ℝ} (_ : 1 ≤ δ) {B : ℕ},
        AchievableModel2Det .singleSet n X Y δ η B → 1 - (subsetBallCard n δ : ℝ)⁻¹ ≤ η) ∧
     (∀ {X Y : Fin 2} (_ : X ≠ Y) {δ : ℝ} (_ : 0 ≤ δ),
        AchievableModel2Det .singleSet 2 X Y δ 0 1) ∧
     (∀ {X Y : Fin 2} (_ : X ≠ Y) {δ ε η : ℝ} (_ : 0 ≤ δ) {B : ℕ},
        AchievableModel2Prob .singleSet 2 X Y δ ε η B ↔ AchievableModel1 .singleSet 2 X Y ε η B)) ∧
    -- (8) Trivial 0-query uniform guessing boundary matching Interp. B's `δ ≥ 1` bound exactly
    (∀ (mode : OracleMode) {n : ℕ} (_ : 2 ≤ n) {X Y : Fin n} (_ : X ≠ Y)
        {η : ℝ} (_ : 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η) (B : ℕ),
      ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
        ∀ (m : ℕ) (G : CausalDAG n m) (N : NoiseKernel (Query n) (Answer n mode)),
          1 - η ≤ evalRand π N (Correct G X Y)) ∧
    -- (9) Formal refutations of verbatim specification ambiguities & Guo–Zhao (2026) Def. 7 / Eq. (5) bugs (Props E1–E4c)
    ((∀ (mode : OracleMode) {X Y : Fin 2} (hXY : X ≠ Y),
        let π_empty : RandProtocol (Query 2) (Answer 2 mode) (Output 2) 0 :=
          RandProtocol.ofDet (.halt (some ∅)) trivial
        (∀ (m : ℕ) (G : CausalDAG 2 m) (N : NoiseKernel (Query 2) (Answer 2 mode)),
          evalRand π_empty N (LiteralCorrect G X Y) = 1) ∧
        (∀ (N : NoiseKernel (Query 2) (Answer 2 mode)),
          evalRand π_empty N (Correct (smallUnadjDAG hXY) X Y) = 0)) ∧
     (∀ (mode : OracleMode) (B : ℕ) (π : RandProtocol (Query 3) (Answer 3 mode) (Output 3) B),
        ∃ (O : Query 3 → Answer 3 mode) (N₀ : NoiseKernel (Query 3) (Answer 3 mode)),
          IsValidOracle mode gFwd3 0 1 O ∧ IsValidOracle mode gRev3 0 1 O ∧
          ObeysModel1 O 0 N₀ ∧ ObeysModel2Det mode O 0 N₀ ∧
          min (evalRand π N₀ (Correct gFwd3 0 1)) (evalRand π N₀ (Correct gRev3 0 1)) ≤ 1 / 2 ∧
          min (evalRand π N₀ (LiteralCorrect gFwd3 0 1)) (evalRand π N₀ (LiteralCorrect gRev3 0 1)) ≤ 1 / 2) ∧
     (∀ (mode : OracleMode) (B : ℕ) {η : ℝ}, η < 1 →
        ∃ (n : ℕ) (_ : 4 ≤ n) (X Y : Fin n) (_ : X ≠ Y), ¬ AchievableModel1 mode n X Y 0 η B) ∧
     ((∀ S : Finset (Fin 4), IsValidAdjSet gDesc4 0 1 S ↔ S = {2, 3}) ∧
      (∀ C, ¬ IsLiteralDef7Blocker gDesc4 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ C) ∧
      (MinPrimarySets gDesc4 0 1 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ = {{3}})) ∧
     ((¬ ∃ S : Finset (Fin 4), IsValidAdjSet gMed4 0 1 S) ∧
      IsLiteralDef7Blocker gMed4 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ {3} ∧
      ¬ IsAdmissibleBlocker gMed4 0 1 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ {3}) ∧
     ((∀ S : Finset (Fin 3), IsValidAdjSet gDrop3 0 1 S ↔ S = {2}) ∧
      MinPrimarySets gDrop3 0 1 ⟨⟨1, 2, by decide⟩, ∅, by decide, by decide⟩ = ∅ ∧
      MinPrimarySets gDrop3 0 1 ⟨⟨1, 2, by decide⟩, {0}, by decide, by decide⟩ = {∅})) := by
  -- Helper: `δ ≥ 1` implies `¬ AchievableModel2Det` for `η < 1/2` when `n ≥ 3 ∨ mode = .familySet`
  have hnot_m2det_ge1 : ∀ (mode : OracleMode) {n : ℕ} (hn : 2 ≤ n) (hreg : 3 ≤ n ∨ mode = .familySet)
      {X Y : Fin n} (hXY : X ≠ Y) {δ η : ℝ} (hδ : 1 ≤ δ) (hη : η < 1 / 2) {B : ℕ},
      ¬ AchievableModel2Det mode n X Y δ η B := by
    intro mode n hn hreg X Y hXY δ η hδ hη B hach
    cases mode with
    | familySet =>
      have hlb := model2_delta_ge_one_familySet hn hXY hδ hach
      have hge2 : (2 : ℝ) ≤ ((2 ^ (n - 2) + 1 : ℕ) : ℝ) := by
        have hnat : 2 ≤ 2 ^ (n - 2) + 1 := by
          have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        exact_mod_cast hnat
      have hinv : ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        have h2eq : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        rw [h2eq]
        exact hge2
      linarith
    | singleSet =>
      have hn3 : 3 ≤ n := hreg.resolve_right (by decide)
      have hlb := model2_delta_ge_one_singleSet hn3 hXY hδ hach
      have hK_ge2 : (2 : ℝ) ≤ (subsetBallCard n δ : ℝ) := by
        have hnat : 2 ≤ subsetBallCard n δ := le_trans (by omega) (subsetBallCard_ge hn3 hδ)
        exact_mod_cast hnat
      have hinv : (subsetBallCard n δ : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        have h2eq : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        rw [h2eq]
        exact hK_ge2
      linarith
  -- Helper: exact collapse for `0 ≤ δ < 1`
  have hm2prob_collapse : ∀ (mode : OracleMode) {n : ℕ} {X Y : Fin n} {δ ε η : ℝ},
      0 ≤ δ → δ < 1 → ∀ B : ℕ,
        AchievableModel2Prob mode n X Y δ ε η B ↔ AchievableModel1 mode n X Y ε η B := by
    intro mode n X Y δ ε η hδ0 hδ1 B
    unfold AchievableModel2Prob AchievableModel1
    constructor <;> (rintro ⟨π, hπ⟩; refine ⟨π, fun m G hnoYX O hO N hN => hπ m G hnoYX O hO N ?_⟩)
    · exact (obeysModel2Prob_iff_model1_of_lt_one mode hδ0 hδ1 O ε N).mpr hN
    · exact (obeysModel2Prob_iff_model1_of_lt_one mode hδ0 hδ1 O ε N).mp hN
  have hm2det_collapse : ∀ (mode : OracleMode) {n : ℕ} {X Y : Fin n} {δ η : ℝ},
      0 ≤ δ → δ < 1 → ∀ B : ℕ,
        AchievableModel2Det mode n X Y δ η B ↔ AchievableModel1 mode n X Y 0 η B :=
    fun mode _ _ _ _ _ hδ0 hδ1 B => hm2prob_collapse mode hδ0 hδ1 B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Model (i) sharp threshold for `η ∈ (0, 1/2)`
    intro mode n hn X Y hXY ε η hε0 hη0 hη1
    constructor
    · rintro ⟨B, hB⟩
      by_contra hge; push_neg at hge
      linarith [model1_eps_ge_half_impossibility mode hn hXY hge hB]
    · intro hεhalf
      exact ⟨upperBudget n ε η, model1_upper_bound mode hn hXY hε0 hεhalf (le_of_lt hη0) (Or.inr hη0) le_rfl⟩
  · -- (2) Model (i) exact-correctness threshold (`η = 0`)
    intro mode n hn X Y hXY ε hε0 hε1
    constructor
    · rintro ⟨B, hB⟩
      by_contra hne
      exact model1_eta_zero_impossibility mode hn hXY (lt_of_le_of_ne hε0 (Ne.symm hne)) hε1 hB
    · rintro rfl
      exact ⟨upperBudget n 0 0, model1_upper_bound mode hn hXY le_rfl (by norm_num) le_rfl (Or.inl rfl) le_rfl⟩
  · -- (3) Quantitative sandwich
    intro mode n hn X Y hXY ε η hε0 hε1 hη0 hη1
    exact ⟨fun hcase => model1_upper_bound mode hn hXY hε0 hε1 hη0 hcase le_rfl,
      fun B hB => model1_lower_bound mode hn hXY hε0 hε1 hη0 hη1 hB⟩
  · -- (4) High-noise barrier (`ε ≥ 1/2`)
    intro mode n hn X Y hXY ε η hε B hach
    exact ⟨model1_eps_ge_half_impossibility mode hn hXY hε hach,
      fun hn4 => model1_eps_ge_half_impossibility_ge4 mode hn4 hXY hε hach⟩
  · -- (5) Model (ii-det) sharp threshold & collapse
    intro mode n hn hreg X Y hXY δ η hδ0 hη0 hη1
    refine ⟨?_, fun hδ1 B => hm2det_collapse mode hδ0 hδ1 B⟩
    constructor
    · rintro ⟨B, hB⟩
      by_contra hge; push_neg at hge
      exact hnot_m2det_ge1 mode hn hreg hXY hge hη1 hB
    · intro hδ1
      refine ⟨upperBudget n 0 η, (hm2det_collapse mode hδ0 hδ1 _).mpr ?_⟩
      exact model1_upper_bound mode hn hXY le_rfl (by norm_num) hη0 (Or.inl rfl) le_rfl
  · -- (6) Model (ii-prob) sharp threshold & collapse
    intro mode n hn hreg X Y hXY δ ε η hδ0 hε0 hη0 hη1
    refine ⟨?_, ?_, fun hδ1 B => hm2prob_collapse mode hδ0 hδ1 B⟩
    · intro hηpos
      constructor
      · rintro ⟨B, hB⟩
        constructor
        · by_contra hge; push_neg at hge
          exact hnot_m2det_ge1 mode hn hreg hXY hge hη1 (achievableModel2Det_of_prob hε0 hB)
        · by_contra hge; push_neg at hge
          linarith [model1_eps_ge_half_impossibility mode hn hXY hge (achievableModel1_of_model2Prob hδ0 hB)]
      · rintro ⟨hδ1, hε1⟩
        refine ⟨upperBudget n ε η, (hm2prob_collapse mode hδ0 hδ1 _).mpr ?_⟩
        exact model1_upper_bound mode hn hXY hε0 hε1 hη0 (Or.inr hηpos) le_rfl
    · intro hε1
      constructor
      · rintro ⟨B, hB⟩
        constructor
        · by_contra hge; push_neg at hge
          exact hnot_m2det_ge1 mode hn hreg hXY hge (by norm_num) (achievableModel2Det_of_prob hε0 hB)
        · by_contra hne
          exact model1_eta_zero_impossibility mode hn hXY (lt_of_le_of_ne hε0 (Ne.symm hne)) hε1
            (achievableModel1_of_model2Prob hδ0 hB)
      · rintro ⟨hδ1, rfl⟩
        refine ⟨upperBudget n 0 0, (hm2prob_collapse mode hδ0 hδ1 _).mpr ?_⟩
        exact model1_upper_bound mode hn hXY le_rfl (by norm_num) le_rfl (Or.inl rfl) le_rfl
  · -- (7) Quantitative `δ ≥ 1` barriers & sharp `n = 2` Interp. A split
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn X Y hXY δ η hδ B hach; exact model2_delta_ge_one_familySet hn hXY hδ hach
    · intro n hn X Y hXY δ η hδ B hach; exact model2_delta_ge_one_singleSet hn hXY hδ hach
    · intro X Y hXY δ hδ0; exact n2_singleSet_model2Det_achievable hXY hδ0
    · intro X Y hXY δ ε η hδ0 B; exact n2_singleSet_model2Prob_iff_model1 hXY hδ0
  · -- (8) Trivial 0-query guessing boundary
    intro mode n hn X Y hXY η hη B
    exact trivial_zero_query_guessing mode hn hXY hη B
  · -- (9) Formal refutations (Props E1–E4c)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro mode X Y hXY; exact literal_biconditional_trivialization_n2 mode hXY
    · intro mode B π; exact (causal_direction_necessity_n3 mode B π).2
    · intro mode B η hη; exact unbounded_V_noiseless_impossibility mode B hη
    · exact ⟨guo_zhao_def7_completeness_refutation_Gdesc4.2.1,
        guo_zhao_def7_completeness_refutation_Gdesc4.2.2.1,
        guo_zhao_def7_completeness_refutation_Gdesc4.2.2.2.2⟩
    · exact ⟨guo_zhao_def7_soundness_refutation_Gmed.2.1,
        guo_zhao_def7_soundness_refutation_Gmed.2.2.1,
        guo_zhao_def7_soundness_refutation_Gmed.2.2.2⟩
    · exact ⟨guo_zhao_eq5_completeness_refutation_Gdrop.2.1,
        guo_zhao_eq5_completeness_refutation_Gdrop.2.2.1,
        guo_zhao_eq5_completeness_refutation_Gdrop.2.2.2⟩
