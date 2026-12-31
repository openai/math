module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.HubAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.EarlyFinish

import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigMove
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart.Law.RigEmit
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Sweep

/-!
# From a reel to a package

Choose a chart for each packet. Its projection rig assembles a kit;
these eventually satisfy all kit conditions, including budget by the
capacity part of the chart theorem. Use EarlyFinish (neutral ultralimit)
for one perfect kit, with passive tower, and with traces for sensing.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Filter

namespace Reel.Ready

variable {K P : GField} {r : Request K P} {Ω : Type} {L : Panel.Law Ω}
  {g : Reel r Ω} {c C : ℝ} {f : ∀ i, Chart (g.A i)}
  (h : g.Ready L c)

include h

private lemma node_cut (x : r.A → ℝ) :
    ∀ᶠ i in g.U.f, FitsCut (g.D i) (r.node (g.D i) x) :=
  (h.tendsto.eventually (Rig.node_fit x)).mono fun _ => Rig.Fit.cut

variable (hf : ∀ i, (f i).Law)

include hf

private lemma dye (x : StepProfile K.G) : ∀ᶠ i in g.U.f, (g.A i).Dye x := by
  filter_upwards [h.tendsto.eventually (eventually_admit r x),
    h.tendsto.eventually (eventually_ge_atTop ((r.phase g.S.star).cost x))] with i ha hc
  exact (hf i).dye ha g.S.star hc

private lemma series (hub : HubAPI) (rig : RigThm) (cap : Capacity c C) :
    EarlySeries (e := fun v : r.V => v.val) g.U K.d r.world
      (fun v => r.phase v.val) (r.budget C) L
      (fun i => (g.A i).ladder) (fun i => (f i).rig.kit) := by
  have wave : Rig.Wave g.U.f (fun i => (f i).rig) :=
    ⟨h.tendsto, fun i => (hf i).rig_law hub (h.good i)⟩
  refine ⟨Nat.cast_pos.mpr K.d_pos, fun i => (h.good i).tower,
    (rig wave).valid, (rig wave).wild, ?_⟩
  intro x hx d T w hd ht hw J hj err hb ε hε
  filter_upwards [h.node_cut x, h.tendsto.eventually (cap hx hd ht hw hj hb hε)] with i cut p
  exact p h.price (h.good i) (hf i) cut ((Rig.wide_node ..).trans (max_eq_left hx))

private lemma pack (hub : HubAPI) (rig : RigThm) (early : EarlyFinishThm)
    (cap : Capacity c C) :
    ∃ B : Package r C L, g.Link B := by
  let := h.ci
  obtain ⟨fin⟩ := early (h.series hf hub rig cap)
  let B : Package r C L :=
    ⟨fin.ladder, fin.good, fin.kit, fin.valid, fin.bounded, fin.wild⟩
  refine ⟨B, h.dye hf, ?_⟩
  intro x _
  refine ⟨⟨fun i => (f i).row (r.node (g.D i) x),
    fun i => (f i).send (r.node (g.D i) x), ?_, fin.trace x, ?_⟩⟩
  · exact (h.node_cut x).mono fun i => (hf i).epic
  · intro v hv w J _ _ a b
    refine le_of_eq ((fin.emit x v 0 w J a b).trans ?_)
    apply RankLimit.congr
    exact (h.node_cut x).mono fun i cut => (hf i).rig_emit (h.good i) cut hv w J a b

end Reel.Ready

public theorem engine_glue [ChartAPI] (hub : HubAPI) (rig : RigThm)
    (early : EarlyFinishThm) : EngineTheorem := by
  intro c hc
  obtain ⟨C, hC, cap⟩ := ChartAPI.capacity hc
  refine ⟨C, hC, ?_⟩
  intro K P r Ω _ _ L g h
  choose f hf using fun i => ChartAPI.chart (h.good i)
  exact h.pack hf hub rig early cap

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
