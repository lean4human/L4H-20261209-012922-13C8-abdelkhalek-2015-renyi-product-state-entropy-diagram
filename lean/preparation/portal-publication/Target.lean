import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators ComplexOrder Kronecker
open Matrix

/-- The Rényi orders in equation (6), with a separate value for infinity. -/
inductive RenyiProductDiagram.Order where
  | finite (order : ℝ) (lower : 1 / 2 ≤ order)
  | infinity

/-- A density state in the coordinates of the first orthonormal basis. -/
def RenyiProductDiagram.Density (ι : Type) [Fintype ι] :=
  { ρ : Matrix ι ι ℂ // ρ.PosSemidef ∧ Matrix.trace ρ = 1 }

/-- The outcome law of the coordinate basis. -/
noncomputable def RenyiProductDiagram.firstLaw {ι : Type} [Fintype ι]
    (ρ : RenyiProductDiagram.Density ι) (i : ι) : ℝ :=
  (ρ.val i i).re

/-- The outcome law in the basis with coordinate columns given by the overlap matrix. -/
noncomputable def RenyiProductDiagram.secondLaw {ι : Type} [Fintype ι]
    (U : Matrix ι ι ℂ) (ρ : RenyiProductDiagram.Density ι) (j : ι) : ℝ :=
  ((Uᴴ * ρ.val * U) j j).re

noncomputable def RenyiProductDiagram.maxProbability {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p

/-- Rényi entropy, using natural logarithms and the continuous values at zero probability. -/
noncomputable def RenyiProductDiagram.entropy {ι : Type} [Fintype ι] [Nonempty ι]
    (order : RenyiProductDiagram.Order) (p : ι → ℝ) : ℝ :=
  match order with
  | .finite α _ =>
    if α = 1 then -(∑ i, p i * Real.log (p i))
    else Real.log (∑ i, (p i) ^ α) / (1 - α)
  | .infinity => -Real.log (RenyiProductDiagram.maxProbability p)

/-- Joint outcome law of a product density state in a product basis. -/
def RenyiProductDiagram.productLaw {ι κ : Type}
    (p : ι → ℝ) (q : κ → ℝ) (ij : ι × κ) : ℝ :=
  p ij.1 * q ij.2

def wishpool_target_prop : Prop :=
  ∀ (n₁ n₂ : ℕ) (U₁ : Matrix.unitaryGroup (Fin (n₁ + 1)) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin (n₂ + 1)) ℂ) (α β : RenyiProductDiagram.Order)
    (ρ : RenyiProductDiagram.Density (Fin (n₁ + 1) × Fin (n₂ + 1))),
    ∃ (σ₁ : RenyiProductDiagram.Density (Fin (n₁ + 1)))
      (σ₂ : RenyiProductDiagram.Density (Fin (n₂ + 1))),
      RenyiProductDiagram.entropy α (RenyiProductDiagram.firstLaw ρ) =
        RenyiProductDiagram.entropy α
          (RenyiProductDiagram.productLaw (RenyiProductDiagram.firstLaw σ₁)
            (RenyiProductDiagram.firstLaw σ₂)) ∧
      RenyiProductDiagram.entropy β (RenyiProductDiagram.secondLaw
          ((U₁ : Matrix (Fin (n₁ + 1)) (Fin (n₁ + 1)) ℂ) ⊗ₖ
           (U₂ : Matrix (Fin (n₂ + 1)) (Fin (n₂ + 1)) ℂ)) ρ) =
        RenyiProductDiagram.entropy β
          (RenyiProductDiagram.productLaw (RenyiProductDiagram.secondLaw U₁ σ₁)
            (RenyiProductDiagram.secondLaw U₂ σ₂))
