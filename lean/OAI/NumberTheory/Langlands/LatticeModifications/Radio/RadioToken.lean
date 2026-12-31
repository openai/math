module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainRadio
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

/-!
# Token on the ordinary word

Unlike detector masks, assembled by just independent tensored cuts,
thus commuting with specialization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Rates Compression EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
namespace Radio

variable {S : FieldSetup F} {B : Backdrop} {W : WireSys B.N} [W.Complete] [W.Independent]
  {f : Face} (r : Radio S B W f)

section token

variable (t : Tuner) (H : Geo finiteKit) (off : Badge → Offset S.n F)

@[expose] public def voltage (b : Badge) (hb : b.col ∈ f) (m : Micro) (j : m.Leaf) :
    B.Color W (S.chassis.leafLab B.rates b.chip m j) :=
  B.rep.siren W S.chassis B.rates b.chip m j (S.chassis.knob t H b.chip m j)
    (fun a => r.sing m m.coarse _ (S.chassis.summand m j a)
      (S.chassis.msg t m j a) (Trigger.row off b hb m j a))
    (fun _ => r.hum _ _ _) (r.anchor _ _)

@[expose] public def ticket (b : Badge) (m : Micro) :
    B.Post W (S.chassis.keptLab B.rates b.chip m ⊤) := by
  classical
  exact if hb : b.col ∈ f then B.crate W (fun j =>
    (r.voltage t H off b hb m j).ge (m.peak ^ 2 + m.peak⁻¹)) _ else ⊥

@[expose] public def token (w : Sigils) (off : Badge → Offset S.n F) : B.Cuts S W w :=
  B.crate W (f := S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤)
    (fun i => r.ticket t H off i.1 (zoomMicro i.2)) w

end token

variable {V : WireSys B.N} [V.Complete] [V.Independent] (g : W.Spec V)
  {A : Lab B.K} {ι : Type} {D : ι → Lab B.K}

omit [W.Complete] [V.Complete] in
lemma sp_plan {s h} (q : Weaver.Plan D s A h) (x : ∀ i, B.Post W (D i)) :
    g.sp (B.boxPlan W x q) = B.boxPlan V (fun i => g.sp (x i)) q := by
  induction q with
  | nil => simp only [Backdrop.boxPlan, g.sp_top]
  | cons i _ _ ih =>
    simp only [Backdrop.boxPlan, Backdrop.parcel]
    rw [g.sp_map_iso, g.sp_rect, ih]
  | via e _ ih =>
    simp only [Backdrop.boxPlan, Backdrop.send]
    rw [g.sp_map_iso, ih]

omit [W.Complete] [V.Complete] in
lemma sp_crate (x : ∀ i, B.Post W (D i)) (s : Finset ι) :
    g.sp (B.crate W x s) = B.crate V (fun i => g.sp (x i)) s :=
  sp_plan g _ _

open KitRep WireSys

lemma flag_weave [Fintype ι] (p : Lab.Parts A D) (x : ∀ i, B.Color W (D i)) :
    g.flag ((B.rep.flags W).weave p x) =
      (B.rep.flags V).weave p (fun i => g.flag (x i)) := by
  suffices hh : ∀ {s L h} (q : Weaver.Plan D s L h),
      g.flag ((B.rep.flags W).run x q) = (B.rep.flags V).run (fun i => g.flag (x i)) q from
    hh (Weaver.plan p)
  intro s L h q
  induction q <;> simp only [Weaver.run, flags_unit, flags_act, flags_mul, Spec.flag_zero,
    Spec.flag_trans, Spec.flag_tensor, *]

omit [V.Independent] [W.Independent] in
lemma flag_scale {X} (x : W.Flag X) (u : ℝ) :
    g.flag (x.scale u) = (g.flag x).scale u :=
  RankMono.mapScore2_scale (g.rankMono _) _ _

variable (t : Tuner) (H : Geo finiteKit)

set_option backward.isDefEq.respectTransparency.types false in
lemma flag_voltage (off) (b : Badge) (hb : b.col ∈ f) (m : Micro) (j : m.Leaf) :
    g.flag (r.voltage t H off b hb m j) = (r.along g).voltage t H off b hb m j := by
  unfold voltage siren Chassis.leafLab Chassis.rowLab
  simp only [flags_mul, flags_act, flag_scale g, Spec.flag_trans,
    Spec.flag_tensor, flag_weave]
  rfl

lemma sp_ticket (off) (b : Badge) (m : Micro) :
    g.sp (r.ticket t H off b m) = (r.along g).ticket t H off b m := by
  unfold ticket
  split
  · simp only [sp_crate, ← Spec.ge_flag, flag_voltage]
  · exact g.sp_bot

public theorem sp_token (w off) :
    g.sp (r.token t H w off) = (r.along g).token t H w off := by
  simp only [token, sp_crate, sp_ticket]

end OAI.NumberTheory.Langlands.LatticeModifications.Radio
