module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Sight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.MeterCompare
import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull

/-!
# Reading marks of live and still slot families
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Pairing.Metering.Valid
open Forms
open scoped InnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable [Points k] [Points.HeightAPI k] {m : Metering K}

lemma pull_measure (h : m.Valid) (z : K.G.Z) {i} {x} (hx : x ∈ K.leg b i) (v) :
    let p : K.Pose n := fun _ => z⁻¹
    dist ((m.marking b).put x) ((m.marking b).embed (K.H.pull z v)) ^ 2 =
      z.scale * (K.q b p x + ‖v‖ ^ 2 - 2 * ⟪m.shadow b p x,v⟫_ℝ) := by
  intro p
  have e : K.H.pull z (m.shadow b p x) = m.shadow b 1 x := by
    rw [h.shadow_leg p i hx, ← ContinuousLinearMap.comp_apply, ← Harmonic.pull_mul]
    simp [p, Harmonic.pull_one]
  rw [h.q_pose_leg p i hx,h.inner_scheme,← e,K.H.real_inner_pull,
    ← real_inner_self_eq_norm_sq (K.H.pull z v),
    K.H.real_inner_pull,real_inner_self_eq_norm_sq, show p i = z⁻¹ from rfl,
    TimeGroup.scale_inv]
  field_simp [z.scale_pos.ne']

end Pairing.Metering.Valid

namespace Pairing.Kit.Valid

variable {k : Type} [Field k] {K : Kit k} (h : K.Valid)
include h

/-- From normalized readings. -/
lemma moved (i : Fin 2) (z : K.G.Z) {x : K.R} (hx : K.s.rat x)
    {y : K.A (K.ord 2)}
    (e : ∀ w, K.eval _ ![w,1] y = K.s.tr (z * ![w,1] i) x) (p) :
    K.eval _ p y = K.s.tr (z * p i) x := by
  obtain ⟨w,u,rfl⟩ : ∃ w u, p = fun i => ![w,1] i * u :=
    ⟨_,_,Tower.Level.yPose_covers p⟩
  trans K.s.tr u (K.eval _ ![w,1] y)
  · exact (h.op.read y).equivariant _ _
  · have := h.play
    rw [e, ← mul_assoc,K.s.tr_mul _ u hx]

end Pairing.Kit.Valid

namespace Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable [Points B.k] [Points.FramesAPI B.k]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
local notation "K" => (L.groundKit H)
local notation "b" => (Kit.ord K 2)
open Plaque Spool

variable {A : Diagram d L.H.B} (P : L.Plaque A)
variable {g : P.spool.End →ₐ[B.k] B.model.R} (hg : P.spool.Placed g)
include hg

omit [Points B.k] [Points.FramesAPI B.k] in
lemma rat_act (c) : L.score.rat (g (P.act c)) := by
  apply (hg.embeds.rat).mpr
  rw [meter_rat]
  exact (P.strictAct _).rat

omit [Points B.k] [Points.FramesAPI B.k] in
lemma tr_act (x c) : L.score.tr x (g (P.act c)) = g (P.live.act x c) := by
  obtain ⟨g,hg,rfl⟩ := hg
  have h : L.wires.score.rat (KEnd.hom (P.spool.sendEnd (P.act c))) := by
    rw [hom_sendEnd]
    exact (P.spool.strict_send P.spool _).mpr (P.strictAct c) |>.rat
  erw [AlgHom.comp_apply,(hg.pres L.frame_good).tr _ h]
  change _ = g (P.spool.sendEnd (P.live.act x c))
  apply congrArg g
  apply KEnd.ext
  erw [P.spool.hom_sendEnd, P.spool.hom_sendEnd]
  exact (P.spool.send_wind ..).symm

variable [Points.HeightAPI B.k] {j : H →ₗᵢ[ℂ] L.height}
variable (h : Facing m j)
include h

lemma acts (φ : P.C →ₐ[B.k] (K).A b) (i) (z : L.Z)
    (e : ∀ x c, (K).eval b ![x,1] (φ c) =
      (K).s.tr (z * ![x,1] i) (g (P.act c))) :
    ∃ r, Represents K b (P.p.map φ) r ∧ ∀ a v,
      dist ((m.marking b).point (r a))
        ((m.marking b).vector (Legs.single ℝ i (H.pull z v))) ^ 2 =
        z.scale * L.rowDefect A a (j v) := by
  have ex (c) := h.valid.toValid.moved i z (rat_act P hg c) (fun x => e x c)
  let p : (K).Pose 2 := fun _ => z⁻¹
  have he (c) : (K).eval b p (φ c) = g (P.act c) := by
    have := h.valid.play
    rw [ex,show p i = z⁻¹ from rfl,mul_inv_cancel,(K).s.tr_one (rat_act P hg _)]
  have hi (a) : (P.p.map φ).phi a ∈ (K).leg b i := by
    rw [Framed.phi_map]
    refine (K).mem_leg_of_map _ _ _ (fun c p q t => ?_) _
    erw [ex,ex,t]
  refine ⟨((K).single b i).comp ((P.p.map φ).phi.codRestrict _ hi),
    fun a => (K).total_single .., fun a v => ?_⟩
  rw [LinearMap.comp_apply,Marking.dist_single, LinearMap.codRestrict_apply,
    h.valid.pull_measure _ (hi a),
    h.range P.horizontal P.strict P.reads P.strictAct hg he]

omit hg

public theorem liveSight :
    LiveSight m P.live.tube (fun a v => L.rowDefect A a (j v)) where
  now _ φ hg e := acts P hg h φ _ _ fun x c =>
    (e x c).trans (by rw [one_mul]; exact (tr_act P hg x c).symm)
  then_ f _ φ hg e := acts P hg h φ _ _ fun x c =>
    (e x c).trans (by
      simp only [Matrix.cons_val_one,Matrix.cons_val_zero,mul_one]
      exact (tr_act P hg f c).symm)

public theorem stillSight :
    StillSight m P.still.tube (fun a v => L.rowDefect A a (j v)) := by
  intro _ _ φ hg e
  have := h.valid.play
  refine acts P hg h φ _ _ fun x c => (e x c).trans ?_
  rw [one_mul]
  exact ((K).s.tr_one (rat_act P hg _)).symm

end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve
