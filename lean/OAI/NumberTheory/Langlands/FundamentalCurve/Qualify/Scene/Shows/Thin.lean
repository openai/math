module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Tune
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Jet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Over
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.View
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Stair
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Small
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Display in a quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open MeasureTheory.Langlands SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {E : B.R.wires.SubRightAct (TimeGroup H)} {q : G →ₜ* H}
variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable {C W : B.R.N} {L : ℝ} {t : Tape B.P L} {v : Sight B.P D}
variable {s : Scene t C v} {l : s.ι → (amp t W C).Label G}
variable (showing : s.Shows l) (o : Over B D E q)
include showing o

variable [GermAPI]
variable {A : B.R.N} {Y : NC A}


variable [TangentAPI] [LengthComplete B.R.G] [T2Space H] [SecondCountableTopology H]

theorem Shows.thin (sync : Sync D v.γ v.θ) (h : Member E A Y) :
    ∀ᶠ i in s.F,
      Jet.TestThin ((l i).post q) (B.R.ofN A) (fun z => turn E A z Y)
        (fun I w => s.exhibit W (I,w) i Y) := by
  have := polishSpace_of_lc H
  have ha := SmallIndex.profile H
  filter_upwards [showing.valid,
    gather (gate_small L) fun Z =>
      gather ha fun a => gather ha fun b =>
      guardP fun ab : a ≤ b => guardP fun fit : b ≤ Z.1.profile =>
      gather (SmallIndex.polish (TimeGroup H)) fun z =>
        let vb := showing.view_tick A (Z := Z) (f := b.pull q)
          (fun w => fit (TimeGroup.map q w))
        let va := showing.view_tick A (Z := Z) (f := a.pull q)
          (fun w => (ab.trans fit) (TimeGroup.map q w))
        (vb.grade va (s.view_exhibit W Z (o.mem h))).dist_eq showing.rank
          (vb.grade va (s.view_fixed W Z (turn E A z Y)))
  ] with i hi law
  intro ε he
  obtain ⟨c,hc,T⟩ := s.tune sync (o.mem h) he
  let U := {z | dist (turn E A z Y) Y ≤ ε/2}
  have hU : U ∈ 𝓝 1 :=
    ((continuous_turn o.cover.continuous (A := A) (Y := Y)).dist continuous_const).continuousAt
      (ge_mem_nhds (by simpa [h.one] using half_pos he))
  refine ⟨U,hU,c,hc, ?_⟩
  intro I w a b z ab fit thin
  have den (f : Profile H) : (Jet.Port.slot I).D ((l i).post q) w f (B.R.ofN A) =
      (tLeft _).sub ((l i).slotK I w (f.pull q)) := by
    rw [← hi.slotK_post showing.tape q o.onto]
    rfl
  rw [den, den, s.amp_mult showing.rank, ← Profile.mass_pull (b-a) q o.onto]
  refine (law (I,w) a b ab fit z).trans_le (T (Z := (I,w)) (a := a.pull q)
    (b := b.pull q) (fun _ => ab _) (fun _ => fit _) (fun _ => thin.2 _) _ ?_)
  intro u hu
  rw [o.act h, ← h.inv_dist _ _ z⁻¹, mul_inv_cancel, h.one]
  exact thin.1 (show (b - a) (TimeGroup.map q u) ≠ 0 from hu)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
