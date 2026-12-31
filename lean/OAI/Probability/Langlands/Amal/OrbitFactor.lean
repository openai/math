module

public import OAI.Probability.Langlands.Amal.Sections
import OAI.NumberTheory.Langlands.Meter.MulJoint
import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.Probability.Langlands.Amal.Agreement
import OAI.NumberTheory.Langlands.LabelTensor

/-!
# Sections for a split cocycle

For edge derived from u every section is u • a for a fixed point a
(fixed in the sense of constant, not stabilizer). Jointness of the
section v and u need not be hypothesized. On the second position v₂
commutes with u₁ by positional independence, and u₁ * u₂⁻¹ by the
section condition, so also with u₂; this reflects. Thus we may form
u⁻¹ • v, which is independent of both the W position (section condition)
and the auxiliary battery.
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open Meter
open scoped Ac

variable {G V : Type} [Group G] [MeasurableSpace G] [MeasurableSpace V]
  [MulAction G V] [MeasurableSMul₂ G V]

section

variable {α β : Type*}
  [Lattice α] [BoundedOrder α] [Ranked α]
  [Lattice β] [BoundedOrder β] [Ranked β]

/-- The label u • a. -/
@[expose] public def orbitPt (u : Meter α G) (a : V) : Meter α V :=
  u.map (· • a) (measurable_id.smul measurable_const)

public theorem orbitPt_push (u : Meter α G) (a : V) (f : RankHom α β) :
    (orbitPt u a).push f = orbitPt (u.push f) a := push_map ..

private abbrev act (u : Meter α G) (v : Meter α V) : Meter α V :=
  (u.prod v).map (fun z => z.1 • z.2) measurable_smul

private theorem act_push {u : Meter α G} {v : Meter α V} (h : u.Joint v) (f : RankHom α β) :
    (act u v).push f = act (u.push f) (v.push f) := by
  unfold act
  erw [push_map, h.push_prod]

private theorem act_read {u : Meter α G} {v : Meter α V} {Ω : Type*} [MeasurableSpace Ω]
    {p : Meter α Ω} {f g} (hf : p.Read u f) (hg : p.Read v g) :
    p.Read (act u v) (fun x => f x • g x) :=
  (hf.prod hg).map ..

variable [MeasurableInv G]

private theorem act_cancel {u : Meter α G} {v : Meter α V} (h : u.Joint v) {a : V}
    (hc : act u⁻¹ v = Meter.const _ a) : v = orbitPt u a := calc
  _ = act u (act u⁻¹ v) :=
    h.right.eq (act_read h.left (act_read h.left.inv h.right))
      (.of_forall fun _ => (smul_inv_smul ..).symm)
  _ = _ := by
    rw [hc]
    exact (act_read u.read_self (u.read_const a)).map_eq.symm

variable [MeasurableMul₂ G]

private theorem orbitPt_edge {u v : Meter α G} (h : u.Joint v) (a : V) :
    (u * v⁻¹).Joint (orbitPt v a) ∧ act (u * v⁻¹) (orbitPt v a) = orbitPt u a :=
  have h₂ : (u.prod v).Read (orbitPt v a) (fun z => z.2 • a) := h.right.map ..
  have h₁ : (u.prod v).Read (orbitPt u a) (fun z => z.1 • a) := h.left.map ..
  have he := h.left.mul h.right.inv
  ⟨he.joint h₂, (act_read he h₂).eq h₁ (.of_forall fun _ => by
    beta_reduce; rw [mul_smul, inv_smul_smul])⟩

variable [RankCC α] [StandardBorelSpace G] [StandardBorelSpace V]

private theorem turn {x y : Meter α G} {t s : Meter α V} (h : x.Commute y)
    (k : x.Commute t) (hk : (x * y⁻¹).Joint t) (he : act (x * y⁻¹) t = s) :
    y.Commute t ∧ act x⁻¹ s = act y⁻¹ t := by
  have w : y⁻¹.Commute t := k.inv_left.hasMul_left hk.commute h.inv_right.mul.inv_left
  have l := (k.prod_left w h.inv_right.joint).joint
  have hx := l.left.left h.inv_right.joint
  have hy := l.left.right h.inv_right.joint
  subst s
  exact ⟨by simpa only [inv_inv] using w.inv_left,
    (act_read hx.inv (act_read (hx.mul hy) l.right)).eq
      (act_read hy l.right) (.of_forall fun _ => by
        beta_reduce; rw [mul_smul, inv_smul_smul])⟩
end

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {R W : C}
  [MeasurableInv G] [MeasurableMul₂ G]
  [StandardBorelSpace G] [S.Independent] [S.Complete]

private theorem ratio (u : S.Label W G) (R : C) :
    u.edge.lcyl R = (u.cyl W).lcyl R * ((u.lcyl W).lcyl R)⁻¹ := by
  unfold Meter.edge Meter.cross Meter.lcyl
  rw [(u.commute_cyl_lcyl u).inv_right.joint.push_mul, push_inv]

public theorem orbitPt_section (u : S.Label W G) (a : V) (hr : S.mass R = 1) :
    VecSection u.edge ((orbitPt u a).lcyl R) := by
  have h : ((u.cyl W).lcyl R).Joint ((u.lcyl W).lcyl R) :=
    (u.commute_cyl_lcyl u).joint.push _
  refine ⟨hr, cyl13_lcyl .., ?_, ?_⟩
  · rw [ratio, cyl13_lcyl]
    simp only [lcyl, orbitPt_push]
    exact (orbitPt_edge h a).1
  · rw [ratio, cyl13_lcyl, cyl12_lcyl]
    simp only [lcyl, cyl, orbitPt_push]
    exact (orbitPt_edge h a).2

public theorem orbitPt_all [StandardBorelSpace V] {u : S.Label W G} {v : S.Label (R ⊗ₒ W) V}
    (hw : 0 < S.mass W) (hv : VecSection u.edge v) :
    ∃ a : V, v = (orbitPt u a).lcyl R := by
  have hj := hv.joint
  have he := hv.shared
  rw [ratio] at hj he
  have wu : ((u.cyl W).lcyl R).Commute ((u.lcyl W).lcyl R) := (u.commute_cyl_lcyl u).push _
  obtain ⟨w, hw'⟩ := turn wu
    (v.commute_cyl13_lcyl u).symm hj he
  rw [← cyl13_lcyl] at w
  have hp : 0 < (S.rankCyl13 W (X := R) (Z := W)).scale := by simpa
  have h : (u.lcyl R).Joint v := ((commute_push_iff hp).mp w).joint
  suffices hc : ∃ a, act (u.lcyl R)⁻¹ v = Meter.const _ a by
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, (act_cancel h ha).trans (orbitPt_push ..).symm⟩
  refine solo_const (by rw [hv.battery]; exact zero_lt_one) hw ?_ ?_
  · dsimp only [Agree, cyl13, lcyl]
    rw [act_push h.inv_left, act_push h.inv_left, push_inv, push_inv]
    change act ((u.lcyl R).cyl13 R)⁻¹ (v.cyl13 R) = _
    rw [cyl13_lcyl, (show v.cyl13 R = v.lcyl R from hv.indep)]
  · unfold cyl12 cyl13
    rw [act_push h.inv_left, act_push h.inv_left, push_inv, push_inv]
    rw [← cyl12_lcyl, ← cyl13_lcyl] at hw'
    exact hw'

end OAI.Probability.Langlands.Amal

