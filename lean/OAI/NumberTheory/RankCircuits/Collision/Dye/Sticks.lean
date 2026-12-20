/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Shade
public import OAI.NumberTheory.RankCircuits.Collision.Dye.LeakRefund
public import OAI.NumberTheory.RankCircuits.Collision.Dye.SignRefund

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
set_option synthInstance.maxSize 4096

open Igneous VF
open scoped Square.CastFees
namespace Sign
variable [PlaceAPI] {z : Archive} {s : Slot} {p : HPrime}

private theorem harvest (hs : z.main.Live s)
    (hp : z.main.Has p) (hu : ¬ z.k.Ram p)
    (pay : p ∈ z.vf.roof.pays)
    (e : ℕˢ) (c) (hc : NF.Whole c) (cheap : z.main.Cheap (z.main.scalar c))
    (f A) (ha : z.main.OkLocal (p := p) A)
    (eq : z.main.atPrime p (sign z) =
      shade z.main p f * z.main.vertical p (z.main.scalar c) +
      z.main.vertical p (z.main.powMat p e) * A)
    {r : ℝˢ} (hr : 0 ≤ r) (rs : r ≤ z.vf.roof.bar)
    (depth : r * s.b ≤ₐ[z.main.sharp.v] z.main.fare p e - s.t * p.log)
    (U) :
    let g := z.main.br s (sign z)
    let b := z.vf.body s 0
    z.main.G.res r * (g.image U).leak U ≤ b.rebate b g U U +
      z.main.G.res r * ((z.main.ver s (z.main.scalar c)).image U).leak U := by
  intro g b
  have v := z.vf.ready_coat.worn p hp
  have sg : b.Spec b p g _ :=
    (z.vf.slot_spec_iff ..).mpr (z.main.slot_spec_br hs hp 0 0 v v
      (ok z).cheap ((ok z).flies hu s _))
  have co := z.main.ok_scalar hc
  have cg : b.Spec b p (z.main.ver s (z.main.scalar c)) _ :=
    (z.vf.slot_spec_iff ..).mpr (z.main.slot_spec_ver hs hp 0 0 v v cheap (co.flies s p _))

  refine le_trans (leak_refund sg cg U U (by rtrop only [hr,rs]) (by rtrop only [hr,rs]) ?_)
    (add_le_add (b.refund_le b g U U pay) le_rfl)
  refine (shadow_image z.main hs hp v hu e co ha f eq _).trans (sup_le_sup_left ?_ _)
  refine z.main.powY_range_le hs hp v (by trop) ?_
  unfold Mode.flag
  split <;> simp only [mul_zero,mul_one] <;> trop only [depth]

private theorem has_stamp (z : Archive) :
    ∃ p : HPrime, z.main.Has p ∧ ¬ z.k.Ram p ∧ p ∈ z.vf.roof.pays ∧
      p.num ≼ 1 ∧ ∀ e, Shadow z p e := by
  obtain ⟨p,hp,q⟩ := postmark z
  have h : z.main.Has (std p) := Camp.main.standard_mem _
  refine ⟨_, h, ?_, (z.vf.pays_iff _).mpr ⟨h,fun r => r.not_small (Archive.numStd p)⟩,
    Archive.numStd p,q⟩
  intro hr
  have j := z.staff.ram _ hr
  standardize with j
  exact hp.not_ge (z.E.bad_le p j)

variable [SQ.Passage]


theorem sticks {o : Output z} (d : Dawn o) (hs : s.Good gS) (t) :
    (z.main.br s (sign z)).image ((o.Y s).cut t) ⊆ₐ[gS] (o.Y s).cut t := by
  obtain ⟨p,hp,hu,pay,small,q⟩ := has_stamp z
  let e := z.main.step p (Q 2000000)
  obtain ⟨c,hc,cs,f,A,ha,eq⟩ := q e
  have distance : z.main.fare p e =ₐ[z.main.G.v] Q 2000000 :=
    z.main.step_approx hp (by trop)
  have cost : pin.Mod (z.main.price (z.main.scalar c)) := by
    trop only [z.main.price_scalar hc, cs, distance]
  have P := harvest (s := s) (by trop only [hs]) hp hu pay e c hc (by trop only [cost])
    f A ha eq (r := Q 1500000) (by trop) (by trop) (by trop only [distance,hs,small])
    ((o.Y s).cut t)
  have tiny := ((d.stable (s := s) (by trop only [hs]) t).scalar c cost).tiny
  rw [Sub.leAt_eye]
  rtrop only [P, rebate_mod d hs t, tiny, Sub.leak_nonneg
    ((z.main.br s (sign z)).image ((o.Y s).cut t)) ((o.Y s).cut t)]

end Sign
end OAI.NumberTheory.RankCircuits.Collision
