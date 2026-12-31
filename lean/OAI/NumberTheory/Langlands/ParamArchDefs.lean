module

public import OAI.NumberTheory.Langlands.ArchBlock
public import OAI.NumberTheory.Langlands.Param.FactorDefs
public import OAI.NumberTheory.Langlands.LocalFieldArch
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic

/-!
# Archimedean parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace ArchBlock

/-- Character of the complex multiplicative group with given angular weight and normalized
exponent. -/
def weightChar (a : ℤ × ℂ) (z : ℂˣ) : ℂ :=
  (z.val / ‖z.val‖ : ℂ) ^ a.1 * Complex.exp (a.2 * (2 * Real.log ‖z.val‖))

/-- Character of the block on the Weil-group element corresponding to z. -/
def complexChar (b : ArchBlock) (z : ℂˣ) : ℂ :=
  (b.weights.map (weightChar · z)).sum

/-- Character on z*j. -/
def jChar (b : ArchBlock) (z : ℂˣ) : ℂ :=
  match b with
  | real e _ => b.complexChar z * (-1) ^ e.val
  | plane .. => 0
  | complex .. => b.complexChar z

/-- Predicate characterizing block parameters (for blocks of matching degree). -/
def Matches (b : ArchBlock) (P : Param (LocalWeil K)) : Prop :=
  (∀ z, P.char (LocalWeil.ofComplex K z) = b.complexChar z) ∧
  (∀ z, P.char (LocalWeil.ofComplex K z * LocalWeil.j K) = b.jChar z)

/-- Parameter of a block. Zero for mismatched degree. -/
@[no_expose] def param (b : ArchBlock) : Param (LocalWeil K) :=
  if b.degree = absDegree K then Classical.epsilon (b.Matches K) else 0

theorem param_eq_zero (b : ArchBlock) (hd : b.degree ≠ absDegree K) : b.param K = 0 :=
  ite_eq_right hd

theorem matches_param_of_exists (b : ArchBlock) (hd : b.degree = absDegree K)
    (hex : ∃ P, b.Matches K P) : b.Matches K (b.param K) := by
  rw [param, ite_eq_left hd]
  exact Classical.epsilon_spec hex

end ArchBlock

namespace Param

variable {K} (P : Param (LocalWeil K))

/-- Multiset of irreducible blocks of an archimedean parameter. -/
def archBlocks : Multiset ArchBlock :=
  P.decode (ArchBlock.param K) (fun b => b.degree = absDegree K)

/-- Shifts for the real gamma factor. -/
def shifts : Multiset ℂ :=
  P.archBlocks.bind ArchBlock.shifts

/-- Epsilon factor for the standard (positive trace) additive character. -/
def archEps : ℂˣ :=
  (P.archBlocks.map ArchBlock.eps).prod

open Classical in
/-- Characters of the complex multiplicative group upon restriction; angular weights relative
to a chosen continuous embedding. -/
def weights (σ : K →+* ℂ) : Multiset (ℤ × ℂ) :=
  if σ = archEmb K then P.archBlocks.bind ArchBlock.weights
  else (P.archBlocks.bind ArchBlock.weights).map fun a => (-a.1, a.2)

theorem weights_archEmb : P.weights (archEmb K) = P.archBlocks.bind ArchBlock.weights := by
  rw [weights, ite_eq_left rfl]

end Param
end OAI.NumberTheory.Langlands
