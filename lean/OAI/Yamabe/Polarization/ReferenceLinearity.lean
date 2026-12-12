module

public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.TorusCap.Cigar.TransmissionRank
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Polarization.SobolevSpaces
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.TorusCap.DiskBundle.SpinFlatReference
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.CentralizerCoordinates
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Manifolds.Bundle.FormCurvature

/-!
Both arrows of the linearized cap problem at the reference configuration commute with the
complex structures.
-/

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 512
open scoped Yamabe.NormedInstances

namespace Yamabe.Polarization
open TorusCap Manifolds Sobolev Monopole Gauge Index.GaugeSign

local notation "T" => Spin4 × DiagonalTorus
local notation "B" => (1 : Bundle DiskBundle SpinGaugeGroup)
local notation "B₀" => (1 : Bundle DiskBundle T)

private def toral : T →G SpinGaugeGroup :=
  SpinGaugeGroup.proj.comp ((SmoothGroupHom.id Spin4).prodMap DiagonalTorus.gauG)

private theorem reduction (θ : Solder DiskBundle E4) (t : TorusAngles) :
    ∃ c : Connection DiskBundle T, joinedConnection B θ (DiskBundle.referenceConnection t) = Connection.push toral c := by
  let da := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℂ _
  refine ⟨fun x => (θ.leviCivita (B).rotationBundle x).prod (da.smulRight ((-(2 * Real.pi)) • t)), ?_⟩
  unfold Connection.push
  simp only [toral, SmoothGroupHom.dLie_comp, SpinGaugeGroup.dLie_proj, SmoothGroupHom.dLie_prodMap,
             SmoothGroupHom.dLie_id, DiagonalTorus.dLie_gauG]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · exact Eq.refl (θ.leviCivita (B).rotationBundle x v)
  · change DiskBundle.referenceConnection t x v = TorusAngles.lie (da v • ((-(2 * Real.pi)) • t))
    rw [map_smul, map_smul]
    rfl

section
variable {p : SymbolAction} (hp : IsPolarization B (fun _ => p))
  (ht : ∀ g : T, changeFrame (toral g) p = p)
  (θ : Solder DiskBundle E4) (t : TorusAngles)
  {c : Connection DiskBundle T} (hc : joinedConnection B θ (DiskBundle.referenceConnection t) = Connection.push toral c)

private def adjointRepresentation := SpinGaugeGroup.adGauge.comp toral
private abbrev positiveSpinorRepresentation := SpinGaugeGroup.pos.comp toral

private theorem adjoint_bundle : (B).gaugeAlgebraBundle =
    (B₀).push adjointRepresentation := by rw [Bundle.gaugeAlgebraBundle_one, Bundle.push_one]
private theorem positive_spinor_bundle : (B).positiveSpinors =
    (B₀).push positiveSpinorRepresentation := by rw [Bundle.positiveSpinors_one, Bundle.push_one]

include hc

private theorem adjoint_connection :
    Connection.ad AdjointGaugeGroup (DiskBundle.referenceConnection t) = Connection.push adjointRepresentation c := by
  rw [adjointRepresentation, Connection.push_comp, ← hc, SpinGaugeGroup.adGauge, Connection.push_comp, joinedConnection, push_adj_joinConn]
  rfl

include ht

private theorem infinitesimal_action_commutes {u : DiskBundle → GaugeAlgebra}
    (hu : (B).gaugeAlgebraBundle.SmoothSection 1 u) (x : DiskBundle) :
    orbitDerivative B (DiskBundle.referenceConnection t) (fun y => p.1 (u y)) x =
      configurationAction (fun _ => p) x (orbitDerivative B (DiskBundle.referenceConnection t) u x) := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    let A := Connection.ad AdjointGaugeGroup (DiskBundle.referenceConnection t)
    change -((B).gaugeAlgebraBundle.covariantDerivativeWithin A (fun y => p.1 (u y)) _ x v) = p.1 (- (B).gaugeAlgebraBundle.covariantDerivativeWithin A u _ x v)
    rw [map_neg, neg_inj]
    dsimp only [A]
    rw [adjoint_connection θ t hc]
    rw [adjoint_bundle] at hu ⊢
    exact Bundle.covariantDerivativeWithin_equiv_apply B₀ c adjointRepresentation adjointRepresentation (Set.mem_univ x) uniqueDiffOnLeaves_univ rfl p.1
      (fun g v => (adGauge_of_changeFrame (ht g).symm v).symm) (hu x) v
  · exact (map_zero p.2).symm

include hp

private theorem principal_operator_commutes {u : Configuration DiskBundle}
    (hu : (B).configDifferences.SmoothSection 1 u) (x : DiskBundle) :
    principalOp B θ (DiskBundle.referenceConnection t) (fun y => configurationAction (fun _ => p) y (u y)) x =
      outputAction (fun _ => p) x (principalOp B θ (DiskBundle.referenceConnection t) u x) := by
  apply Prod.ext
  · -- Covariant exterior derivative commutes by naturality, then DualityComponents projection.
    let a : Form DiskBundle GaugeAlgebra 1 := fun y => Alternating.of1 (u y).1
    let A := Connection.ad AdjointGaugeGroup (DiskBundle.referenceConnection t)
    have ha : ((B).gaugeAlgebraBundle.forms 1).SmoothSection 1 a := fun y => (hu y).A.alternatingTensors_of1
    change DualityComponents.plusVia (θ x) ((B).gaugeAlgebraBundle.covariantExteriorWithin A (fun y => Alternating.map p.1 (a y)) _ x) =
      DualityComponents.mapL p.1 (DualityComponents.plusVia (θ x) ((B).gaugeAlgebraBundle.covariantExteriorWithin A a _ x))
    dsimp only [A]
    rw [adjoint_bundle] at ha ⊢
    rw [adjoint_connection θ t hc,
        Bundle.covariantExteriorWithin_map_equivariant c (Set.mem_univ x) uniqueDiffOnLeaves_univ (P := B₀) rfl adjointRepresentation adjointRepresentation p.1
          (fun g v => (adGauge_of_changeFrame (ht g).symm v).symm) (ha x),
        DualityComponents.plusVia_apply, DualityComponents.plusVia_apply, ← DualityComponents.plus_map]
    rfl
  · -- Similarly for the covariant derivative, then Clifford contraction.
    have hv := hu.v
    let A := Connection.push SpinGaugeGroup.pos (joinedConnection B θ (DiskBundle.referenceConnection t))
    change Dirac.contract Spinor.cliff (θ x)
        ((B).positiveSpinors.covariantDerivativeWithin A (fun y => p.2 (u.v y)) _ x) =
      p.2 (Dirac.contract Spinor.cliff (θ x) ((B).positiveSpinors.covariantDerivativeWithin A u.v _ x))
    dsimp only [A]
    rw [hc, ← Connection.push_comp]
    rw [positive_spinor_bundle] at hv ⊢
    rw [Dirac.contract_apply_sum E4.basis, Dirac.contract_apply_sum E4.basis, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Bundle.covariantDerivativeWithin_equiv_apply B₀ c positiveSpinorRepresentation positiveSpinorRepresentation (Set.mem_univ x) uniqueDiffOnLeaves_univ rfl p.2
          (fun g v => (pos_of_changeFrame (ht g).symm v).symm) (hv x),
        Spinor.cliff_apply, Spinor.cliff_apply]
    exact DFunLike.congr_fun (hp.comm x _).symm.eq _

end

/-- Exact complex linearity of the two arrows at the reference configuration. -/
public theorem IsPolarization.complex_linear_at_reference [hB : Fact ((B).Regular ⊤)]
    {p : SymbolAction}
    (hp : IsPolarization B (fun _ => p))
    (hi : ∀ s d, changeFrame (SpinGaugeGroup.proj (s, DiagonalTorus.gauge d)) p = p)
    {q : Equation DiskBundle} (hq : q.RegularBackground (B).rotationBundle)
    (hα : q.rotationConnection = q.solderForm.leviCivita (B).rotationBundle) (hr : ∀ x, fderiv ℝ (q.prescription x) 0 = 0)
    {t : TorusAngles} {m : ℕ} [HighOrder m] {z : ConfigurationSpace B (m+1)} (hz : configuration z = DiskBundle.referenceConfiguration t) :
    (∀ u, (configurationAction B (m+1)).velocity z (hp.gaugeStructure (m+2) u) =
      hp.fieldStructure (m+1) ((configurationAction B (m+1)).velocity z u)) ∧
    (∀ u, fderiv ℝ (monopoleMap B q m) z (hp.fieldStructure (m+1) u) =
      hp.equationStructure m (fderiv ℝ (monopoleMap B q m) z u)) := by
  obtain ⟨c, hc⟩ := reduction q.solderForm t
  have ht : ∀ g : T, changeFrame (toral g) p = p := fun g => hi g.1 g.2
  have hA : (B).adjointGaugeBundle.SmoothConnection ⊤ (DiskBundle.referenceConnection t) := (DiskBundle.xSm_referenceConfiguration t).A
  rw [← sobolevOrbitDerivative_eq_velocity hA hz, fderiv_Q_eq_Principal _ _ hq hA hα hr z hz]
  have hu (n : ℕ) [HighOrder n] : (1 : ℕ∞) + 4 ≤ n := by
    exact_mod_cast (show 1 + 4 ≤ n from le_trans (by decide) (high_order n))
  have hθ : (B).rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => hq.solder x (Set.mem_univ _)
  constructor
  · intro u
    refine HilbertSections.ext (fun x => ?_)
    rw [hp.fieldStructure_apply, sobolevOrbitDerivative_apply hB.out hA, sobolevOrbitDerivative_apply hB.out hA,
        funext (hp.gaugeStructure_apply u)]
    exact infinitesimal_action_commutes ht q.solderForm t hc (u.property.smoothSection hB.out.gaugeAlgebraBundle (hu _)) x
  · intro u
    refine HilbertSections.ext (fun x => ?_)
    rw [hp.equationStructure_apply, Principal_apply hB.out hθ hA, Principal_apply hB.out hθ hA,
        funext (hp.fieldStructure_apply u)]
    exact principal_operator_commutes hp ht q.solderForm t hc (u.property.smoothSection hB.out.configDifferences (hu _)) x

end Yamabe.Polarization

end

end OAI
