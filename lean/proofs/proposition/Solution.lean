import Target
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators ComplexOrder Kronecker
open RenyiProductDiagram

private noncomputable def witnessLaw (ij : Fin 2 × Fin 2) : ℝ :=
  if ij = (0, 0) then 121 / 196 else 25 / 196

private theorem witness_nonneg (ij : Fin 2 × Fin 2) : 0 ≤ witnessLaw ij := by
  unfold witnessLaw
  split <;> norm_num

private theorem witness_sum : ∑ ij, witnessLaw ij = 1 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, witnessLaw]

private noncomputable def witnessState : Density (Fin 2 × Fin 2) := by
  refine ⟨Matrix.diagonal (fun ij => (witnessLaw ij : ℂ)), ?_, ?_⟩
  · exact Matrix.PosSemidef.diagonal fun ij => Complex.zero_le_real.mpr (witness_nonneg ij)
  · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, witness_sum, Complex.ofReal_one]

private theorem witness_firstLaw : firstLaw witnessState = witnessLaw := by
  funext ij
  simp [firstLaw, witnessState]

private theorem firstLaw_nonneg {ι : Type} [Fintype ι] (ρ : Density ι) (i : ι) :
    0 ≤ firstLaw ρ i :=
  (Complex.nonneg_iff.mp (ρ.property.1.diag_nonneg (i := i))).1

private theorem firstLaw_sum {ι : Type} [Fintype ι] (ρ : Density ι) :
    ∑ i, firstLaw ρ i = 1 := by
  simpa [firstLaw, Matrix.trace, Complex.re_sum] using congrArg Complex.re ρ.property.2

private theorem secondLaw_one {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Density ι) :
    secondLaw 1 ρ = firstLaw ρ := by
  funext i
  simp [secondLaw, firstLaw]

private theorem witness_max : maxProbability witnessLaw = 121 / 196 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro ij _
    unfold witnessLaw
    split <;> norm_num
  · calc
      121 / 196 = witnessLaw (0, 0) := by simp [witnessLaw]
      _ ≤ maxProbability witnessLaw := Finset.le_sup' witnessLaw (Finset.mem_univ _)

private theorem positive_max {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (mass : ∑ i, p i = 1) : 0 < maxProbability p := by
  by_contra! h
  have hsum : ∑ i, p i ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    exact (Finset.le_sup' p hi).trans h
  linarith

private theorem sqrt_sum_pos {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (mass : ∑ i, p i = 1) : 0 < ∑ i, Real.sqrt (p i) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have h : 0 < p i := hmax ▸ positive_max p mass
  exact (Real.sqrt_pos_of_pos h).trans_le
    (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (p j)) hi)

private theorem witness_sqrt_sum :
    ∑ ij, Real.sqrt (witnessLaw ij) = 11 / 14 + 3 * (5 / 14) := by
  have large : Real.sqrt (121 / 196) = 11 / 14 := by
    rw [show (121 / 196 : ℝ) = (11 / 14) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have small : Real.sqrt (25 / 196) = 5 / 14 := by
    rw [show (25 / 196 : ℝ) = (5 / 14) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, witnessLaw, large, small]

private theorem sum_two_from {M : Type} [AddCommMonoid M] (f : Fin 2 → M) (i : Fin 2) :
    ∑ j, f j = f i + f (1 - i) := by
  fin_cases i <;> simp [Fin.sum_univ_two, add_comm]

/-- The two observed moments force the other three probabilities to be equal. -/
private theorem equal_remaining {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (mass : x + y + z = 3 * (25 / 196))
    (rootMass : Real.sqrt x + Real.sqrt y + Real.sqrt z = 3 * (5 / 14)) :
    x = 25 / 196 ∧ y = 25 / 196 ∧ z = 25 / 196 := by
  have dx := sq_nonneg (Real.sqrt x - 5 / 14)
  have dy := sq_nonneg (Real.sqrt y - 5 / 14)
  have dz := sq_nonneg (Real.sqrt z - 5 / 14)
  have hs : (Real.sqrt x - 5 / 14) ^ 2 + (Real.sqrt y - 5 / 14) ^ 2 +
      (Real.sqrt z - 5 / 14) ^ 2 = 0 := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz]
  have ex : Real.sqrt x - 5 / 14 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (Real.sqrt x - 5 / 14) ^ 2 = 0)
  have ey : Real.sqrt y - 5 / 14 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (Real.sqrt y - 5 / 14) ^ 2 = 0)
  have ez : Real.sqrt z - 5 / 14 = 0 :=
    sq_eq_zero_iff.mp (by linarith : (Real.sqrt z - 5 / 14) ^ 2 = 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sq_sqrt hx, sub_eq_zero.mp ex]
    norm_num
  · rw [← Real.sq_sqrt hy, sub_eq_zero.mp ey]
    norm_num
  · rw [← Real.sq_sqrt hz, sub_eq_zero.mp ez]
    norm_num

/-- A binary product law with these two entropy values would have nonzero determinant. -/
private theorem no_product_match (p r : Fin 2 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hpm : ∑ i, p i = 1) (hrm : ∑ i, r i = 1)
    (hhalf : entropy (.finite (1 / 2) le_rfl) witnessLaw =
      entropy (.finite (1 / 2) le_rfl) (productLaw p r))
    (hinf : entropy .infinity witnessLaw = entropy .infinity (productLaw p r)) : False := by
  let q := productLaw p r
  have hq (ij : Fin 2 × Fin 2) : 0 ≤ q ij := mul_nonneg (hp ij.1) (hr ij.2)
  have hqm : ∑ ij, q ij = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q, productLaw, ← Finset.mul_sum, hrm, mul_one, hpm]
  have logMax : Real.log (maxProbability witnessLaw) = Real.log (maxProbability q) := by
    simp only [entropy, neg_inj] at hinf
    exact hinf
  have maxEq : maxProbability q = 121 / 196 := by
    rw [← witness_max]
    exact (Real.log_injOn_pos (positive_max witnessLaw witness_sum)
      (positive_max q hqm) logMax).symm
  have logRoots : Real.log (∑ ij, Real.sqrt (witnessLaw ij)) =
      Real.log (∑ ij, Real.sqrt (q ij)) := by
    have notOne : (1 / 2 : ℝ) ≠ 1 := by norm_num
    simp only [entropy, notOne, ite_false, ← Real.sqrt_eq_rpow] at hhalf
    exact (div_left_inj' (sub_ne_zero.mpr (Ne.symm notOne))).mp hhalf
  have rootEq : ∑ ij, Real.sqrt (q ij) = 11 / 14 + 3 * (5 / 14) := by
    rw [← witness_sqrt_sum]
    exact (Real.log_injOn_pos (sqrt_sum_pos witnessLaw witness_sum)
      (sqrt_sum_pos q hqm) logRoots).symm
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have largest : q (i, j) = 121 / 196 := hmax.symm.trans maxEq
  have rootLargest : Real.sqrt (q (i, j)) = 11 / 14 := by
    rw [largest, show (121 / 196 : ℝ) = (11 / 14) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have expand (f : Fin 2 × Fin 2 → ℝ) :
      ∑ ij, f ij = (f (i, j) + f (i, 1 - j)) + (f (1 - i, j) + f (1 - i, 1 - j)) := by
    rw [Fintype.sum_prod_type, sum_two_from _ i,
      sum_two_from (fun b => f (i, b)) j, sum_two_from (fun b => f (1 - i, b)) j]
  rw [expand q, largest] at hqm
  rw [expand (fun ij => Real.sqrt (q ij)), rootLargest] at rootEq
  obtain ⟨topRight, bottomLeft, bottomRight⟩ :=
    equal_remaining (hq (i, 1 - j)) (hq (1 - i, j)) (hq (1 - i, 1 - j))
      (by linarith) (by linarith)
  have determinant : q (i, j) * q (1 - i, 1 - j) = q (i, 1 - j) * q (1 - i, j) := by
    simp only [q, productLaw]
    ring
  rw [largest, topRight, bottomLeft, bottomRight] at determinant
  norm_num at determinant

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨σ₁, σ₂, halfEq, infEq⟩ :=
    claim 1 1 1 1 (.finite (1 / 2) le_rfl) .infinity witnessState
  change entropy .infinity (secondLaw
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) witnessState) =
    entropy .infinity (productLaw (secondLaw 1 σ₁) (secondLaw 1 σ₂)) at infEq
  rw [Matrix.one_kronecker_one, secondLaw_one, secondLaw_one, secondLaw_one,
    witness_firstLaw] at infEq
  rw [witness_firstLaw] at halfEq
  exact no_product_match (firstLaw σ₁) (firstLaw σ₂)
    (firstLaw_nonneg σ₁) (firstLaw_nonneg σ₂) (firstLaw_sum σ₁) (firstLaw_sum σ₂)
    halfEq infEq
