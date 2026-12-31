module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Helm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Weigh
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Twin
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Send
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic

/-!
# Square weighing
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
variable {X : L.Spool}
lemma weight_cabin (j) :
    (cabin H w).weight j = j.val.scale + 1 := by
  unfold Desk.weight Pairing.Kit.weight
  rw [Fin.sum_univ_two]
  change j.val.scale + TimeGroup.scale 1 = _
  rw [TimeGroup.scale_one]

lemma cabin_bound (j) : 1 ≤ (cabin H w).weight j := by
  rw [weight_cabin]
  exact le_add_of_nonneg_left j.val.scale_pos.le

lemma near_const {F : Form X.gen} (h : ∃ c, L.transverse.Within F X.h.form (.refl _) c) :
    (cabin H w).Near L.transverse X (fun _ => F) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun _ => h.mono (le_mul_of_one_le_right h.nonneg (cabin_bound _))⟩

open scoped CompactlySupported
variable [ContinuousConstSMul L.ground.Z L.ground.Pt]
variable [B.R.Spot]

omit [L.Running] in
lemma Trail.wind {x} {p : C_c(L.CompactPt, ℝ)} (h : L.Trail X.h X.h p x) (z) :
    L.Trail X.h X.h (L.ground.turn z p) (X.wind X z x) := by
  have r := (X.rat_send X x).mpr h.rat
  refine ⟨?_,?_,?_⟩
  · rw [← X.rat_send, X.send_wind]
    exact L.wires.score.rat_tr z r
  · intro y hy
    rw [← X.strictAt_send, X.send_wind]
    apply Scores.StrictAt.tr
    rw [X.strictAt_send]
    exact h.wandering _ (by rwa [MulAction.orbit_smul])
  · intro y
    rw [Ground.turn_apply, ← X.depth_send, X.send_wind, EReal.coe_mul]
    erw [L.wires.score.depth_tr _ _ r]
    apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr z.scale_pos.le)
    change L.ground.Pt at y
    have a := h.compact (z • (y : L.ground.Pt))
    rwa [← X.depth_send] at a

open Pairing ED Forms
variable [Points B.k] [Division] [Algebra K0 B.k] [Points.FramesAPI B.k]
variable {m : Metering (L.groundKit H)} [L.WindowDepth] [Pattern.CylRules L.ground.K]
variable (h : Helm w m) (Q : Quote (L := L) w)

variable {s : L.Z → Form X.gen} {δ : ℝ}
include h

lemma base_step (hx : X.Pos) (c : X.Course s Q.p Q.q δ) :
    (cabin H w).Step L.transverse X (fun j => s j.val) (fun _ => s Q.r.f)
      Q.add Q.sub (δ + δ*(Q.r.f.scale+1)) := by
  have we {p : C_c(L.CompactPt, ℝ)} (e : tsupport p ⊆ (w.C : Set _)) := EchoBid.disc_gap Q.gap e e le_rfl
  obtain ⟨-,i,F,hp,hq,c⟩ := c
  have k : (cabin H w).Step L.transverse X (fun _ => F) (fun j => s j.val)
      (w.unary 0 (Q.p-Q.α)) (w.unary 0 (Q.q-Q.α)) δ :=
    .via (fun j => X.windIso j.val i)
      ((h.legs 0).lower h.launch.ready.market hx i.hom (we (Q.fits _ (by simp))) hp)
      ((h.legs 0).lower h.launch.ready.market hx i.inv (we (Q.fits _ (by simp))) hq)
      (fun j => by rw [weight_cabin]; exact c j.val)
  have k' : (cabin H w).Step L.transverse X (fun _ => F) (fun _ => s Q.r.f)
      (w.unary 1 (L.ground.turn Q.r.f Q.p-Q.α))
      (w.unary 1 (L.ground.turn Q.r.f Q.q-Q.α)) (δ*(Q.r.f.scale+1)) :=
    .via (fun _ => X.windIso Q.r.f i)
      ((h.legs 1).lower h.launch.ready.market hx (X.windIso Q.r.f i).hom
        (we (Q.fits _ (by simp))) (hp.wind Q.r.f))
      ((h.legs 1).lower h.launch.ready.market hx (X.windIso Q.r.f i).inv
        (we (Q.fits _ (by simp))) (hq.wind Q.r.f))
      (fun j => (c _).mono (le_mul_of_one_le_right (c _).nonneg (cabin_bound j)))
  exact k.symm.trans h.launch.ready h.launch.tariff k'

variable [L.denoms.Workshop]

lemma mixed_step (hx : X.Pos) (hδ : 0 ≤ δ)
    {a b : w.Disc} (ha : Q.lo.Inside a) (hb : b.Inside Q.hi)
    (c : X.Slip s w.S a.face b.face δ) :
    (cabin H w).Step L.transverse X (fun _ => s Q.r.f) (fun j => s j.val)
      Q.plus Q.minus (δ*(Q.r.f.scale+1) + δ) := by
  obtain ⟨d,G,t,c⟩ := c.mixed
  have en : 0 ≤ δ*(Q.r.f.scale+1) :=
    mul_nonneg hδ (add_nonneg Q.r.f.scale_pos.le zero_le_one)
  have k : (cabin H w).Step L.transverse X (fun _ => G) (fun _ => s Q.r.f)
      (w.unary 1 (Q.r.note Q.lo - Q.α)) (w.unary 1 (-Q.r.note Q.hi - Q.α))
      (δ*(Q.r.f.scale+1)) := by
    obtain ⟨i,e⟩ := t.isUnit (τ := fun _ : ↑(w.Sᶜ) => Q.r.f) (fun _ => b.off Q.r.off)
    obtain ⟨l,r⟩ := Q.r.lower Q.gap (h.legs 1) h.launch.ready.market ha hb hx t i e
    exact ⟨i,l,r,fun j => (c _ Q.r.off (b.off Q.r.off) _ (congrFun e j)).mono
      (le_mul_of_one_le_right en (cabin_bound j))⟩
  have k' : (cabin H w).Step L.transverse X (fun _ => G) (fun j => s j.val)
      (w.graph Q.lo) (-w.graph Q.hi) δ := by
    obtain ⟨i,e⟩ := t.isUnit (τ := Subtype.val) (fun j : ↑(w.Sᶜ) => b.off j.prop)
    obtain ⟨l,r⟩ := h.toll.lower h.launch.ready.market ha hb hx t i e
    exact ⟨i,l,r,fun j => by rw [weight_cabin]; exact c _ j.prop (b.off j.prop) _ (congrFun e j)⟩
  exact k.symm.trans h.launch.ready h.launch.tariff k'

public theorem weigh : Weigh w m := by
  intro Q a b ha hb z zf δ hδ hm y e ε hy he hp hq hε
  obtain ⟨d,_,X,t,r,ht,hz,hf,c,s⟩ := hm
  let v := freeze t Q.r.f
  have hv : v.Works L.yBack L.hScalar :=
    ⟨ht.pos,fun x => h.launch.ready.back.const
      (ht.paints.strict h.launch.ready.back _ x), fun _ => ht.fabric _⟩
  have g (u : Tube L.Z d X) {x} (e : Aimed m u r x δ) :
      (cabin H w).Goal (m.marking _) u r x δ :=
    fun _ _ k => e _ _ k.placed k.eval
  have ex : 0 ≤ Q.r.f.scale * δ := mul_nonneg Q.r.f.scale_pos.le hδ
  let k := δ*(Q.r.f.scale+1)+δ + (δ+δ*(Q.r.f.scale+1))
  have hη : δ+δ+(δ+δ) < ε-k := by unfold k; linarith
  obtain ⟨_,nb⟩ := c.1
  have n : (cabin H w).Near L.transverse X ((cabin H w).lats t 0) :=
    ⟨_,fun j => (weight_cabin j).symm ▸ nb j.val⟩
  have e₀ := Desk.twin h.launch.ready h.launch.tariff h.launch.weaving h.launch.transfers
    hv ht (g v hf) (g t hz) rfl
    (near_const ⟨_,nb Q.r.f⟩) (near_const (s.local_fee _ Q.r.off)) n
    (mixed_step h Q ht.pos hδ ha hb s) (base_step h Q ht.pos c)
    hp hq hη
  exact h.launch.issue hy he e₀ (by linarith) (le_of_eq (add_sub_cancel k ε))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
