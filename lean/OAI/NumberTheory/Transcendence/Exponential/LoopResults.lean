module

public import OAI.NumberTheory.Transcendence.Exponential.Loop
public import OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction
public import OAI.NumberTheory.Transcendence.MixedTate.CurveType
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer

import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems
import OAI.NumberTheory.Transcendence.Groups.MatrixFieldMore
import OAI.NumberTheory.Transcendence.Groups.Motion.Power

/-! Loop system results and extensions. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Curves Groups Arith

theorem LoopTheorem.assemblyStep (h : PathCharacterObstruction) : LoopTheorem :=
  fun K _ S hS _ _ _ X hX G hc hz hd hi =>
    h K S X hX hS G (hi.motion hz) hc hz (hd.mono qbar)

theorem LoopGrowing.assemblyStep [CurveTopo] [Perfect] [IteratedComparison]
    [HybridTransfer] (b : GrowingTransfer) (h : MixedTate.CurveType) : LoopGrowing := by
  intro K _ S n _ _ X hX p hp ι _ x hx
  have hf : LinearHybridDiophantineType (matrixField qbar p : Set ℂ) :=
    LinearHybridDiophantineType.mono h (by
      rw [← hp.matrixField_eq]
      exact hX.matrixField_le)
  have grow := hf.algebraicClosure.growing ι x (fun i => (hx i).isIntegral)
  exact ⟨grow, b grow⟩

variable {K L : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
    {n : Type} [Fintype n] [DecidableEq n]
    {X : RSys qbar (↥S × ↥(GK K)) n} {G : Subgroup (GL n ℂ)}

theorem _root_.OAI.NumberTheory.Transcendence.Groups.Motion.sysBase [NumberField L] (h : Motion G S X.T)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, X.T (p, a * b) = X.T (p, a) * X.T (p, b))
    (e : K ≤ L) :
    Motion G S (sysBase e X).T := by
  have : (Subgroup.inclusion (GK_antitone e)).range.FiniteIndex := by
    rw [Subgroup.inclusion_range]
    infer_instance
  exact h.restrict_finiteIndex hc hm (Subgroup.inclusion (GK_antitone e))

theorem PathCharacterObstruction.potential (h : PathCharacterObstruction)
    (hS : Sᶜ.Finite) (hX : PotentialPathGenerated X)
    (hm : ∀ p a b, X.T (p, a * b) = X.T (p, a) * X.T (p, b))
    (motion : Motion G S X.T)
    (hz : ZClosed (G : Set (GL n ℂ))) (hc : ZConnected (G : Set (GL n ℂ)))
    (hd : DefinedOver qbar (G : Set (GL n ℂ))) :
    TorsorCharObstruction G X.P := by
  obtain ⟨L, _, e, hL⟩ := hX
  exact h L S (sysBase e X) hL hS G (motion.sysBase hc hm e) hz hc hd

end OAI.NumberTheory.Transcendence.Exponential
