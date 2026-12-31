module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Launch
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Stage.Retention
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Potential
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette.Latched.Latch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.LayerStair
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# The laws of the engine built from a launched stage
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}
variable {I : Type} {Q : Palette S K.G I}

theorem stairLaw (hf : F.SlotLaw) : StairLaw F := by
  intro X A d hd
  rw [← hf.layer_eq_stair, hf.rk_layer X d hd]

theorem extract (hf : F.SlotLaw) (hx : X.Regular) {p : S.Flag A → Prop}
    {x : (F.slot X).Cut A} (h : Layers p x) :
    ∃ (ι : Type) (_ : Fintype ι) (G : Grid X ι) (d : ι → S.Flag A),
      (∀ i, (d i).InRange 0 1) ∧ (∀ i, p (d i)) ∧ x = G.table F d := by
  obtain ⟨ι, inst, Y, pt, d, hd⟩ := h
  let G : Grid X ι := ⟨Y, hx, fun i => (hd i).1, pt⟩
  refine ⟨ι, inst, G, d, fun i => (hd i).2.1, fun i => (hd i).2.2.1,
    G.eq_table hf d x (fun i => ?_)⟩
  exact (hd i).2.2.2.trans (hf.layer_eq_stair ..)

namespace Launch

theorem payload (h : Off X Y) : Payload K X.thick Y.thick :=
  ⟨h.regular, h.apart⟩

variable [Ambient R] [Full R] [Trimmed R] [PeelAPI] [ResponseAPI]
variable (z : Launch P D Q) {x : (F.slot X).Cut Q.core} (hx : Drive x)
include hx

theorem fire : Fires P D z.core x := by
  obtain ⟨_, _, G, d, _, _, rfl⟩ := extract z.stage.slot hx.regular hx.layers
  exact z.stage.ignite z.coreOK G d

theorem fire_full : Fires P D z.full (Q.expand x) := by
  obtain ⟨_, _, G, d, _, _, rfl⟩ := extract z.stage.slot hx.regular hx.layers
  rw [Palette.expand, push_table z.stage.slot]
  exact z.stage.ignite z.fullOK G _

variable (hy : Off X Y)
include hy

theorem latched (pos : 0 < X.mass) (κ : ℝ) (hk : 0 < κ)
    (hl : Layers (fun d => Q.Latched S.screen (d.scale κ) 1) x) :
    Q.Latched (F.slot Y) ((z.engine.react x Y).scale (κ / X.mass)) 1 := by
  have hk' := inv_pos.mpr hk
  suffices h : Q.Latched (F.slot Y) ((z.engine.react x Y).scale X.mass⁻¹) κ⁻¹ by
    have e : ((z.engine.react x Y).scale X.mass⁻¹).scale κ =
        (z.engine.react x Y).scale (κ * X.mass⁻¹) :=
      Score2.toScore_injective (Score.scale_scale _ (inv_pos.mpr pos).le hk.le)
    simpa only [e, div_eq_mul_inv, mul_inv_cancel₀ hk.ne'] using h.scale hk'.le hk.le
  obtain ⟨_, _, G, d, hd, hfix, rfl⟩ := extract z.stage.slot hx.regular hl
  refine z.stage.retention (stairLaw z.stage.slot) z.coreOK z.coreOK.neutral z.doubleOK
    z.repeatKey hx.high pos (Q.cold.scale κ⁻¹) ?_ G d hd (payload hy) Q.latch z.latch ?_
  · intro s
    rw [Score2.toScore_scale, Score.ge_scale _ hk']
    exact z.cold _
  · intro i
    have h := (hfix i).scale zero_le_one hk'.le
    have e : ((d i).scale κ).scale κ⁻¹ = d i := by
      apply Score2.toScore_injective
      simp [Score.scale_scale _ hk.le hk'.le, hk.ne']
    rwa [e, mul_one] at h

theorem replies :
    D.Replies z.full X (D.read (Q.expand x)) Y (z.engine.full x Y) := by
  have f := z.fire_full hx
  have e : z.engine.full x Y = answer D z.full (Q.expand x) Y :=
    z.stage.cylinder z.couple (b.r.neutral _) z.stage.mount.clear (z.fire hx) f (payload hy)
  rw [e]
  have hr := f.answers (payload hy)
  refine ⟨payload hy, hr.range z.stage f.signal (payload hy), fun t => ?_⟩
  filter_upwards [eventually_gt_atTop Y.thick.mass] with w hw using hr t hw

theorem press :
    D.Tension z.full (Q.expand x) (D.read (Q.expand x)) Y (z.engine.full x Y) :=
  z.tension.tension (z.fire_full hx).drive (Eventually.of_forall fun _ => rfl) (z.replies hx hy)

omit hy [Full R] [Trimmed R] [PeelAPI] [ResponseAPI] in
theorem budget : z.engine.budget x = D.wood z.full (Q.expand x) := by
  rw [Engine.budget, z.fee hx.regular, SideDeck.wood, moment_high hx.high]
  rfl

omit hy [Full R] [Trimmed R] [PeelAPI] [ResponseAPI] in
theorem allowance (hi : Y.side = .high) :
    z.engine.allowance x Y = D.rateCap z.full (Q.expand x) Y := by
  rw [Engine.allowance, z.budget hx]
  dsimp only [SideDeck.rateCap]
  rw [moment_high hx.high, moment_high hi]

theorem flame : z.engine.Flame x Y := by
  have f := z.fire hx
  have hr := f.answers (payload hy)
  have press := z.press hx hy
  refine {
    range := ?_, mean := fun pos => ?_, crop := ?_, latch := fun _ => z.latched hx hy,
    send := ?_, mismatch := ?_, bill := ?_ }
  · rw [← moment_high hx.high]
    exact hr.range z.stage f.signal (payload hy)
  · exact (hr.mean z.stage f.signal (payload hy) pos).trans (z.stage.moment _ _ hx.high)
  · intro _ m off
    exact hr.crop z.stage f.signal (payload hy) m (payload off) (f.answers (payload off))
  · intro low W _ _ d h
    rw [z.fee hy.regular, z.budget hx]
    exact press.send low d h W
  · intro hi _ _ d Y' h _ off
    rw [z.allowance hx hi]
    simpa only [Engine.full, Beam.flag_run, Rack.d1_run, Engine.gap] using
      press.mismatch d Y' h _ (fun i => z.replies hx (off i))
  · intro hi
    rw [z.allowance hx hi, Engine.cost, ← moment_high hx.high]
    simp only [z.fee hy.regular]
    exact press.bill

omit hx hy

public theorem law : z.engine.Law where
  toFeeLaw := z.feeLaw
  flame := z.flame
  pot_zero hd hz := z.stage.pot_zero hd.high (z.fire hd).signal hz
  pot_lower hd c r _ _ hc ha hb := by
    refine z.stage.pot_lower hd.high (z.fire hd).signal ((Q.cold.scale c).addConst r) ?_ ha hb
    intro s
    rw [Score2.toScore_addConst, Score.ge_addConst, Score2.toScore_scale, Score.ge_scale _ hc]
    exact z.cold _
  pot_step := by
    intro A X A' x w x' hx hw _ he
    obtain ⟨p,q,ha,he,rfl,rfl⟩ := he
    dsimp only [engine]
    rw [(z.stage.read_extend z.core p q ha he x').potential]
    have f := z.fire hx
    have hp : Payload K A.thick X.thick := ⟨hw.regular,ha⟩
    exact z.stage.pot_step f.signal hw.high hp (z.fire hw).drive (f.answers hp)

end Launch
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
