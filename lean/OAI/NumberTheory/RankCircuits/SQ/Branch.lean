/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Act

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)

variable {A : z.branch}

@[internal] def partner (p : HPrime) (A : z.branch) : z.localMat p :=
  ★(fun v σ => A ((frobeniusAt v)⁻¹ * σ))

theorem partner_ok {p} (h : z.OkLocal (z.atPrime p A)) : z.OkLocal (partner p A) := by
  rw [z.okLocal_atPrime] at h
  standardize with h
  intro v σ i j
  exact h _ (v.comp σ.toRingEquiv.toRingHom) i j

theorem partner_link (p) (A : z.branch) :
    ∀ v σ, z.atPrime p A v σ = partner p A v (z.k.asHigh v 1 σ) := by
  standardize
  intro v σ
  simp only [pow_one,inv_mul_cancel_left]


def actBr (s : Slot) (i : k.Rix) (A : z.branch) : k.node s i ⟶ₕ k.node s i :=
  z.beam (k.low s i) k.B (k.prime i)
    (z.atPrime (k.prime i) A) (partner (k.prime i) A)

@[legal] theorem legal_actBr : Legal k.actBr := by unfold actBr; legal

variable {i : k.Rix} {s : Slot}

variable [PlaceAPI]

theorem actBr_lo (hs : z.Live s) (h : z.FliesB s (k.prime i) .canon .canon A) :
    (k.actBr s i A).comp (k.lo s i) =
      (k.lo s i).comp (z.brY s (k.prime i) .canon .canon A) := by
  by_cases hit : k.Hit s i
  · have ok := z.flies_ok h
    rw [sub_self, z.powMat_zero, z.vertical_one, z.one_mulL] at ok
    have c := z.coherent_unram (k.distant i).unram
    exact (z.beam_commOn (k.pairing s i) hs hit.low_le k.live_B le_rfl
      ok (partner_ok ok) (c _) (c _) (partner_link (k.prime i) A)).1
  · exact Hom.ext fun _ => k.miss_eq hit _ _

theorem actBr_comm (hs : z.Live s) (h : z.FliesB s (k.prime i) .canon .canon A)
    {x} (hx : z.k.IntegralAt (k.prime i) (z.scalar x)) :
    (k.actBr s i A).comp (k.act s i (z.scalar x)) =
      (k.act s i (z.scalar x)).comp (k.actBr s i A) := by
  have f := z.fliesV hx s .canon
  have v := z.valid_canon
  apply cancelₕ (k.lo_surj hs i)
  rw [Hom.comp_assoc,k.act_lo hs hx,← Hom.comp_assoc,k.actBr_lo hs h]
  conv_rhs => rw [Hom.comp_assoc,k.actBr_lo hs h,← Hom.comp_assoc,k.act_lo hs hx]
  unfold Plates.brY Plates.verY
  rw [Hom.comp_assoc, ← z.fly_mul hs (k.has i) v v v h f,
    Hom.comp_assoc, ← z.fly_mul hs (k.has i) v v v f h, z.scalar_commL]

theorem actBr_tuned (hs : z.Live s) (h : z.FliesB s (k.prime i) .canon .canon A) :
    (k.actBr s i A).comp (k.tuned s i .canon) =
      (k.tuned s i .canon).comp (z.brY s (k.prime i) .canon .canon A) := by
  have e :
      (k.actBr s i A).comp (k.act s i (z.powMat k.p₀ k.offset)) =
      (k.act s i (z.powMat k.p₀ k.offset)).comp (k.actBr s i A) :=
    k.actBr_comm hs h ((z.ok_powMat k.p₀ k.offset).integralAt _)
  rw [k.tuned_canon hs i, ← Hom.comp_assoc, e, Hom.comp_assoc, k.actBr_lo hs h, Hom.comp_assoc]

theorem actBr_tunedAt (hs : z.Live s) (h : z.FliesB s (k.prime i) .canon .canon A) (d) :
    (k.actBr s i A).comp (k.tunedAt s d i .canon) =
      (k.tunedAt s d i .canon).comp (z.brY s (k.prime i) .canon .canon A) := by
  have e : (k.actBr s i A).comp (k.turn s d i) = (k.turn s d i).comp (k.actBr s i A) :=
    k.actBr_comm hs h ((z.ok_scalar (k.dial_whole d i)).integralAt _)
  rw [tunedAt, ← Hom.comp_assoc, e, Hom.comp_assoc, k.actBr_tuned hs h, Hom.comp_assoc]

end OAI.NumberTheory.RankCircuits.SQ.Setup
