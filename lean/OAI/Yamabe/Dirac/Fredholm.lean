module
public import OAI.Yamabe.Dirac.SobolevOperators
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Analysis.Fredholm.Index
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Elliptic.Adjoint
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Yamabe.Elliptic.FredholmTheory
import OAI.Yamabe.Elliptic.SobolevOperator

namespace OAI

/-!
# Dirac operators on Sobolev spaces

High-order Sobolev realization and its Fredholm properties on closed
manifolds. For arbitrary (one-sided) Clifford operator, the Laplacian
is Fredholm of index zero. For two-sided Clifford, the Dirac operator
itself is Fredholm; its index is independent of the connection, and
reverses sign under chirality exchange. None of these statements
require a Levi-Civita compatibility hypothesis.
-/

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Dirac

open Manifolds Sobolev
open scoped Yamabe.NormedInstances

sobModels X M
variable [CompactSpace X]
  {G E S T : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {rot : G →G (E ≃L[ℝ] E)}

namespace CliffordAction

variable (r : CliffordAction rot S T)
  (m : ℕ) [HighOrder m]
  {P : Bundle X G} {θ : Solder X E} {A A' : Connection X G}
  (hP : P.Regular ⊤) (hθ : θ.Regular (P.push rot) ⊤) (hA : P.SmoothConnection ⊤ A)

include hP hθ hA

theorem H_apply (u : (P.push r.ρ).SobolevSections (m+1)) :
    (r.sobolevOperator m θ P A u : X → T) = r.operator θ P A u := by
  borelize X
  exact funext <| (r.sym.firstOrder hP hθ hA).sobolevOperator_apply (hP.push _) (hP.push _) u

theorem oppositeSobolev_apply (u : (P.push r.τ).SobolevSections (m+1)) :
    (r.oppositeSobolev m θ P A u : X → S) = r.neg θ P A u := by
  borelize X
  exact funext <| (r.sym'.firstOrder hP hθ hA).sobolevOperator_apply (hP.push _) (hP.push _) u

theorem compact_H_sub (hA' : P.SmoothConnection ⊤ A') :
    IsCompactOperator ⇑(r.sobolevOperator m θ P A - r.sobolevOperator m θ P A') := by
  borelize X
  exact (r.sym.firstOrder hP hθ hA).sobolevOperator_compact_sub (m := m) (r.sym.firstOrder hP hθ hA') (hP.push _) (hP.push _)

theorem compact_oppositeSobolev_sub (hA' : P.SmoothConnection ⊤ A') :
    IsCompactOperator ⇑(r.oppositeSobolev m θ P A - r.oppositeSobolev m θ P A') := by
  borelize X
  exact (r.sym'.firstOrder hP hθ hA).sobolevOperator_compact_sub (m := m) (r.sym'.firstOrder hP hθ hA') (hP.push _) (hP.push _)

theorem lap_fredholm [Boundaryless X] :
    (r.sobolevLaplacian m θ P A).IsFredholm ∧ (r.sobolevLaplacian m θ P A).index = 0 := by
  borelize X
  have hsym (x ξ v) (t : ℝ) (ht : 0 ≤ t) (hne : 0 < t ∨ ξ ≠ 0)
      (he : t • v = r.oppositeSymbol θ x ξ (r.principalSymbol θ x ξ v)) : v = 0 := by
    let e := (Gram.std E).inverse (ξ ∘L (θ x).inverse)
    change t • v = r.ς e (r.σ e v) at he
    have he' : (t + ‖e‖^2) • v = 0 := by
      rw [add_smul, he, r.cliff e, neg_add_cancel]
    by_cases hpos : 0 < t + ‖e‖^2
    · exact (smul_eq_zero.mp he').resolve_left hpos.ne'
    have hzero := (le_of_not_gt hpos).antisymm (add_nonneg ht (sq_nonneg _))
    obtain ⟨ht0,h0⟩ := (add_eq_zero_iff_of_nonneg ht (sq_nonneg _)).mp hzero
    have he0 : e = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    apply r.principalSymbol_injective hθ x ξ (hne.resolve_left (not_lt.mpr ht0.le))
    change r.σ e v = r.σ e 0
    rw [he0, map_zero]
    rfl
  have h := (r.sym.firstOrder hP hθ hA).lap_fredholm (r.sym'.firstOrder hP hθ hA)
    (hP.push _) (hP.push _) hsym m 0
  unfold Elliptic.sobolevLaplacian at h
  rw [zero_smul, add_zero] at h
  exact h

end CliffordAction

namespace CliffordPair

variable [Boundaryless X]
variable (r : CliffordPair rot S T)
  (m : ℕ) [HighOrder m]
  {P : Bundle X G} {θ : Solder X E} {A A' : Connection X G}
  (hP : P.Regular ⊤) (hθ : θ.Regular (P.push rot) ⊤) (hA : P.SmoothConnection ⊤ A)

include hP hθ hA

theorem fredholm : (r.sobolevOperator m θ P A).IsFredholm := by
  borelize X
  exact (r.sym.firstOrder hP hθ hA).isFredholm (hP.push _) (hP.push _) (r.principalSymbol_bij hθ) m

theorem index_flip :
    (r.flip.sobolevOperator m θ P A).index = -(r.sobolevOperator m θ P A).index := by
  borelize X
  have he : (r.sobolevOperator m θ P A).index = (r.sobolevOperator (m+1) θ P A).index := by
    obtain ⟨_, _, _, _, _, h⟩ := (r.sym.firstOrder hP hθ hA).exists_adjoint (hP.push _) (hP.push _)
    exact (h.index (r.principalSymbol_bij hθ) m).trans (h.index (r.principalSymbol_bij hθ) (m+1)).symm
  rw [he]
  apply eq_neg_of_add_eq_zero_left
  exact ((fredholm r.flip m hP hθ hA).index_comp (fredholm r (m+1) hP hθ hA)).symm.trans
    (CliffordAction.lap_fredholm r.toCliffordAction m hP hθ hA).2

theorem index_congr (hA' : P.SmoothConnection ⊤ A') :
    (r.sobolevOperator m θ P A).index = (r.sobolevOperator m θ P A').index :=
  (fredholm r m hP hθ hA').index_eq_of_compact_sub
    (CliffordAction.compact_H_sub r.toCliffordAction m hP hθ hA hA')

end CliffordPair

end Yamabe.Dirac

end
end OAI
