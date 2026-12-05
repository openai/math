module

public import OAI.Yamabe.Localization.CollarGauge
public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import OAI.Yamabe.TorusCap.BoundaryGauge.Action
public import OAI.Yamabe.TorusCap.TraceDecomposition
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeSobolev
import OAI.Yamabe.TorusCap.Boundary.GaugeOnAction
import OAI.Yamabe.Manifolds.Bundle.TraceConvergence
import OAI.Yamabe.TorusCap.BoundaryGauge.Slice

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.SeamRestriction

/-!
# Coulomb and guard correction

After cylindrical limit aligned to model, the seam trace can be brought into
the Coulomb slice by small BoundaryGauges corrections. TemporalGauge size smallness then
holds for *any* cylindrical extensions of the composite boundary gauge.
-/

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge Set Filter Topology
open Manifolds.Bundle

def ExtendsBoundaryGauge (a : Cyl → SpinGaugeGroup) (g : BoundaryGauges) : Prop :=
  ∀ y, a (0,y) = SpinGaugeGroup.gauge (g y)

def ConnectedBoundaryGauge (a : Cyl → SpinGaugeGroup) : Prop :=
  ∃ g : BoundaryGauges, g ∈ connectedComponent 1 ∧ ExtendsBoundaryGauge a g

structure SmallCoulombTrace (ρ : ℝ) (t : TorusAngles) (w : Configuration Cyl) : Prop where
  neg : size .neg t w < ρ
  pos : size .pos t w < ρ
  coulomb : ∃ v : TangentialTrace, ⇑v = shadow w ∧ TangentialTrace.longitudinalProjection t (v - referenceTrace t) = 0

/-- Can gauge into guard and slice. Only trace of gauge is specified. -/
def HasGaugedTrace (s : Set Cyl) (ρ : ℝ) (t : TorusAngles) (w : Configuration Cyl) : Prop :=
  ∃ g : BoundaryGauges, g ∈ connectedComponent 1 ∧
    ∀ a, GaugeOnCollar s 7 a → ExtendsBoundaryGauge a g → SmallCoulombTrace ρ t (adjust a w)

variable {s : Set Cyl} (hs : IsOpen s) (hzero : ∀ y : Tor3, (0,y) ∈ s)
  (hneg : slab .neg ⊆ s) (hpos : slab .pos ⊆ s)
variable {t : TorusAngles} {ρ : ℝ}

include hzero hneg hpos in
theorem SmallCoulombTrace.congr {w w'} (h : SmallCoulombTrace ρ t w) (he : EqOn w' w s) :
    SmallCoulombTrace ρ t w' := by
  constructor
  · rw [size_congr (he.mono hneg)]
    exact h.neg
  · rw [size_congr (he.mono hpos)]
    exact h.pos
  · rw [show shadow w' = shadow w from funext fun y =>
      congrArg (fun ξ => (pack ξ).tan) (he (hzero y))]
    exact h.coulomb

include hs hzero hneg hpos in
theorem gaugedTrace_of_adjust {w : Configuration Cyl} {a : Cyl → SpinGaugeGroup}
    (ha : GaugeOnCollar s 7 a) (hnull : ConnectedBoundaryGauge a)
    (h : HasGaugedTrace s ρ t (adjust a w)) :
    HasGaugedTrace s ρ t w := by
  obtain ⟨f, hf, hp⟩ := hnull
  obtain ⟨g, hg, hgood⟩ := h
  refine ⟨g * f, mul_mem_connectedComponent_one hg hf, ?_⟩
  intro b hb he
  have hk : GaugeOnCollar s 7 (b * a⁻¹) := hb.mul ha.inv
  have hek : ExtendsBoundaryGauge (b * a⁻¹) g := by
    intro y
    rw [Pi.mul_apply, Pi.inv_apply, he y, hp y,
      Gauge.GaugeTrace.mul_apply, map_mul, mul_inv_cancel_right]
  have hm := adjust_mul hs (ha.of_le (by decide)) (hk.of_le (by decide)) w
  rw [inv_mul_cancel_right] at hm
  exact (hgood _ hk hek).congr hzero hneg hpos hm

variable {l : Ultrafilter ℕ}

private theorem ev_uniform {X : Type} [Nonempty X] {P Q : ℕ → X → Prop}
    (h : ∀ x : ℕ → X, (∀ᶠ i in l, P i (x i)) → ∀ᶠ i in l, Q i (x i)) :
    ∀ᶠ i in l, ∀ x, P i x → Q i x := by
  by_contra hn
  have he := (not_eventually.mp hn).eventually
  push Not at he
  let x (i : ℕ) := Classical.epsilon fun y => P i y ∧ ¬ Q i y
  have hx : ∀ᶠ i in l, P i (x i) ∧ ¬ Q i (x i) :=
    he.mono fun i hi => Classical.epsilon_spec hi
  obtain ⟨_, ⟨_, hn⟩, hq⟩ := (hx.and (h x (hx.mono fun _ => And.left))).exists
  exact hn hq

theorem evTG : ∀ᶠ g : BoundaryGauges in 𝓝 1, g ∈ connectedComponent 1 :=
  (Lie.exp_log_ee BoundaryGauges).mono fun _ he =>
    (isPreconnected_range (Lie.continuous_exp BoundaryGauges)).subset_connectedComponent
      ⟨_,Lie.exp_zero BoundaryGauges⟩ ⟨_,he⟩

include hs hzero hneg hpos

theorem rectify (hρ : 0 < ρ) {w : ℕ → Configuration Cyl} {z : Configuration Cyl}
    (hc : trivialB.ConfigConvergesOn l ⊤ w z s)
    (hv : ∀ x ∈ s, z.v x = 0)
    (hflat : ∀ x ∈ s, trivialB.adjointGaugeBundle.curvature z.A x = 0)
    (he : shadow z = referenceTrace t) :
    ∀ᶠ i in l, HasGaugedTrace s ρ t (w i) := by
  obtain ⟨u,u₀,hu,hu₀,hue⟩ := hc.trace_cyl (uniqueDiffOnLeaves_of_isOpen hs) hzero
  have : u₀ = referenceTrace t := TangentialTrace.ext (congrFun (hu₀.trans he))
  rw [this] at hu
  obtain ⟨f,hf,hf₀,hfslice⟩ := (smallTrace_referenceTrace t).fixGauge
  let τ := f ∘ u
  have hτ : Tendsto τ l (𝓝 1) := hf₀ ▸ hf.tendsto.comp hu
  suffices H : ∀ᶠ i in l, ∀ a, GaugeOnCollar s 7 a ∧ ExtendsBoundaryGauge a (τ i) → SmallCoulombTrace ρ t (adjust a (w i)) by
    filter_upwards [H, hτ.eventually evTG] with i hi hiτ
    exact ⟨_, hiτ, fun a ha he => hi a ⟨ha,he⟩⟩
  apply ev_uniform
  intro a ha
  have size_lt (side : Side) (hsub : slab side ⊆ s) :
      ∀ᶠ i in l, size side t (adjust (a i) (w i)) < ρ :=
    (tendsto_size_zero hs hsub (hc.of_le le_top) hτ hv hflat
      (fun y => (congrFun he y).trans (referenceTrace_apply t y))
      (ha.mono fun i hi => ⟨a i, hi.1, hi.2, fun _ _ => rfl⟩)).eventually
        (gt_mem_nhds hρ)
  filter_upwards [size_lt _ hneg, size_lt _ hpos, ha, hue, hu.eventually hfslice]
    with i h₁ h₂ hai hei hi
  have hed : SpinGaugeGroup.vert ∘ edge (a i) = ⇑(τ i) :=
    funext fun y => (congrArg SpinGaugeGroup.vert (hai.2 y)).trans (SpinGaugeGroup.vert_gauge _)
  change ⇑(u i) = shadow (w i) at hei
  refine ⟨h₁, h₂, traceGaugeAction.act (τ i) (u i), ?_, hi.2⟩
  rw [shadow_adjust hs hzero (hai.1.of_le (by decide)), hed, ← hei]
  exact funext (traceGaugeAction_act_eq_onGauge _ _)

theorem GaugeConvergence.gaugedTrace (hρ : 0 < ρ) {w : ℕ → Configuration Cyl} {z : Configuration Cyl}
    {a : ℕ → Cyl → SpinGaugeGroup} (h : GaugeConvergence s l w a z)
    (hnull : ∀ᶠ i in l, ConnectedBoundaryGauge (a i))
    (hv : ∀ x ∈ s, z.v x = 0)
    (hflat : ∀ x ∈ s, trivialB.adjointGaugeBundle.curvature z.A x = 0)
    (he : shadow z = referenceTrace t) :
    ∀ᶠ i in l, HasGaugedTrace s ρ t (w i) := by
  filter_upwards [rectify hs hzero hneg hpos hρ h.conv hv hflat he, hnull, h.sound]
    with i hi hn ha
  exact gaugedTrace_of_adjust hs hzero hneg hpos (ha.of_le le_top) hn hi

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
