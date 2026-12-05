module

public import OAI.Yamabe.Continuation.SaturationHypotheses
import OAI.Yamabe.Continuation.BundleLaplacian

namespace OAI

/-!
# Saturation of the span of resolvent probes
-/

namespace Yamabe.Continuation.ResolventProbe.Saturation

open Manifolds Monopole

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem saturation
    {P : Bundle X SO4} {q : Equation X} {B : Bundle X SpinGaugeGroup} {c : Configuration X}
    (hs : SaturationHypotheses P q B c)
    (σ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (π : AuxiliaryFiber →L[ℝ] V)
    (ho : ∀ g v, ‖σ g v‖ = ‖v‖)
    (hp : ∀ g u, π (uRep g u) = σ g (π u)) :
    SaturationConclusion P q B c σ π := by
  let s (i : IteratedProbe P) (x : X) := π (i.eval q B c x)
  let L := (B.push σ).laplacian q.metric (Connection.push σ (q.conn c.A))
  have law : LaplacianLaws (B.push σ) L := associated_laws hs.hB hs.hg hs.hA σ ho
  have hint (i : IteratedProbe P) :=
    intertwine_lap (g := q.metric) hs.hB hs.hA uRep σ π hp (hs.eval_c2 i)
  have hr (i : IteratedProbe P) : (B.push σ).SmoothSection 2 (s i) := (hint i).1
  have he (i : IteratedProbe P) :
      s i - i.scale • L (s i) =
      fun x => π (i.rhs x (input q B c x, i.tail.eval q B c x)) := by
    unfold s L
    rw [(hint i).2]
    funext x
    rw [← congrFun (hs.eval_helm i) x, Helmholtz, Pi.sub_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
  have hrank (x y : X) :
      Module.finrank ℝ (projSpan P q B c π x) =
      Module.finrank ℝ (projSpan P q B c π y) := by
    apply law.rank_eq s hr
    intro i ε hε a ha
    let j := IteratedProbe.more ⟨ε, hε⟩ ⟨a, ha⟩ i
    refine ⟨j, (he j).trans ?_⟩
    funext z
    exact map_smul π (a z) (i.eval q B c z)
  refine ⟨hr, hrank, ?_⟩
  intro x h f y
  let i := IteratedProbe.start ⟨1, zero_lt_one⟩ f
  have hz : s i = 0 := by
    funext z
    have hmem : s i z ∈ projSpan P q B c π z :=
      Submodule.subset_span ⟨i, rfl⟩
    have hbot : projSpan P q B c π z = ⊥ := by
      rw [← Submodule.finrank_eq_zero, hrank z x, h]
      simp
    rw [hbot] at hmem
    exact hmem
  have hi := he i
  rw [hz, law.zero, smul_zero, sub_self] at hi
  exact congrFun hi.symm y

end Yamabe.Continuation.ResolventProbe.Saturation

end OAI

namespace OAI

/-! Saturation by resolvent probes. -/

namespace Yamabe.Continuation.ResolventProbe

open Manifolds Monopole

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem SaturationHypotheses.saturation
    {P : Bundle X SO4} {q : Equation X} {B : Bundle X SpinGaugeGroup} {c : Configuration X}
    (hs : SaturationHypotheses P q B c)
    (σ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (π : AuxiliaryFiber →L[ℝ] V)
    (ho : ∀ g v, ‖σ g v‖ = ‖v‖)
    (hp : ∀ g u, π (uRep g u) = σ g (π u)) :
    SaturationConclusion P q B c σ π :=
  Saturation.saturation hs σ π ho hp

end Yamabe.Continuation.ResolventProbe

end OAI
