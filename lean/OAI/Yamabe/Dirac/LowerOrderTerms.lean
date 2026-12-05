module
public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.Dirac.SymbolAlgebra
import Mathlib.Tactic.FinCases

namespace OAI

/-!
# Lower-order terms in an orthonormal frame
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open ContinuousLinearMap

variable
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  (σ : E →L[ℝ] S →L[ℝ] T) (ς : E →L[ℝ] T →L[ℝ] S)
  (w : V →L[ℝ] S →L[ℝ] S)

lemma contractTwo_apply (B) :
    contractTwo σ ς B = ∑ i, ∑ j, ς (b i) (σ (b j) (B (b i) (b j))) := by
  rw [contractTwo]
  simp only [comp_apply, contractSymbol_apply b, compL_apply, map_sum]

lemma twistTerm_apply (a d) :
    twistTerm σ ς w a d = ∑ i, ∑ j, ς (b i) (σ (b j) (w (a (b i)) (d (b j)))) := by
  rw [twistTerm, comp_apply, compL_apply, comp_apply, contractTwo_apply b]
  rfl

lemma curvatureTerm_apply (A u) :
    curvatureTerm σ ς w A u =
      (2 : ℝ)⁻¹ • (∑ i, ∑ j, ς (b i) (σ (b j) (w (A ![b i, b j]) u))) := by
  simp only [curvatureTerm, smul_apply, flip_apply, comp_apply, compL_apply, contractTwo_apply b]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hv : ![b i, b j] = Fin.cons (b i) (fun _ ↦ b j) := by
    funext k; fin_cases k <;> rfl
  rw [hv]
  rfl

lemma curvatureTerm_map {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (φ : U →L[ℝ] V) (A : Alternating E U 2) :
    curvatureTerm σ ς w (Alternating.map φ A) = curvatureTerm σ ς (w ∘L φ) A := by
  ext u
  let b := stdOrthonormalBasis ℝ E
  rw [curvatureTerm_apply b, curvatureTerm_apply b]
  rfl

lemma curvatureTerm_add (w' : V →L[ℝ] S →L[ℝ] S) :
    curvatureTerm σ ς (w+w') = curvatureTerm σ ς w + curvatureTerm σ ς w' := by
  ext A u
  simp only [add_apply, curvatureTerm_apply (stdOrthonormalBasis ℝ E), map_add,
    Finset.sum_add_distrib, smul_add]

end Yamabe.Dirac

end

end

end OAI
