/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Silent
public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Flow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Por Velo Stairs MeasureTheory

/-- Squared RMS size of slope. -/
def square (G : Scale) := sts (spread G)

namespace Slope

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable (S : Slope V) (c : Car V)

/-- Render of label plus positive ramp. -/
structure Glint (f : Label) (t : ℝ) (X : V.Flag) : Prop where
  pl : PL f
  nn : 0 ≤ t
  seen : (c.focus.flow _ S.ui t (c.plane.render f)).Seen X.unitPt

variable {f g : Label} {X Y : V.Flag} {t r : ℝ}

lemma base (h : c.Seen f X) : S.Glint c f 0 X :=
  ⟨h.pl, le_rfl, by rw [Focus.flow_zero]; exact h.seen⟩

lemma glint (h : c.Seen f X) (p : 0 ≤ t) :
    S.Glint c f t (adjoin X t S.flag) :=
  ⟨h.pl,p,by rw [adjoin_unit]; exact h.seen.flow S.ui t⟩

include c in
lemma shine : (sts S.flag.nnorm)^2 = square G :=
  (((has_sts (c.focus.norm_bdd S.ui)).pow 2).sts_eq.symm.trans
    (congrArg sts (S.norm_sq c.volume)))



namespace Glint

variable {S c} (a : S.Glint c f t X)
include a

lemma of_tiny (e : Y.nd X ≺ 1) : S.Glint c f t Y :=
  ⟨a.pl, a.nn, a.seen.of_tiny e⟩

lemma shift (k : ℝ) : S.Glint c (fun z => f z+k) t (X.shift (std k) (by trop)) := by
  refine ⟨a.pl.add (.const k),a.nn,?_⟩
  rw [Flag.unitPt_shift,Scale.res_std,c.plane.render_shift a.pl,Focus.flow_shift]
  exact a.seen.shift k

variable (b : S.Glint c g r Y)
include b

lemma ntr : HasSt (X.ntr - Y.ntr) (∫ z, f z - g z ∂c.law) := by
  have i := (c.plane.mean a.pl).sub (c.plane.mean b.pl)
  rw [i.val]
  have h := a.seen.tr.sub b.seen.tr
  rw [sub_sub_sub_cancel_right, Focus.tr_flow _ a.nn, Focus.tr_flow _ b.nn] at h
  have k : sts S.flag.unitPt.tr = 0 := by rw [show S.flag.unitPt.tr = 0 from S.ntr]; exact HasSt.zero.sts_eq
  simpa only [k,mul_zero,add_zero] using h

lemma nd_sq (s : S.Silent c) :
    HasSt (X.nd Y ^ 2) ((∫ z, (f z - g z)^2 ∂c.law) + (t-r)^2 * square G) := by
  have i := (c.plane.distance a.pl b.pl).val
  have k := a.seen.D b.seen
  rw [Focus.D_flow _ s.active a.nn b.nn a.pl b.pl,
      s a.pl, s b.pl,sub_self,mul_zero,add_zero] at k
  rw [i,← S.shine c]
  exact k


lemma seg (s : S.Silent c) {p} (hp : UnitSeg p) :
    S.Glint c (fun z => (1-p)*f z+p*g z) ((1-p)*t+p*r)
      (X.seg Y (std p)) := by
  refine ⟨(a.pl.scale _).add (b.pl.scale _),
    add_nonneg (mul_nonneg hp.compl.1 a.nn) (mul_nonneg hp.1 b.nn), ?_⟩
  rw [Flag.unitPt_seg X Y (by trop),Scale.res_std,
      ← Focus.flow_chord _ s.active a.nn b.nn a.pl b.pl hp]
  exact a.seen.seg b.seen p



lemma gap (s : S.Silent c) {p} (hp : UnitSeg p)
    {l k Z} (d : S.Glint c l k Z) :
    HasSt ((1-G.ofReal p)*Z.nd X^2 + G.ofReal p * Z.nd Y^2 -
           G.ofReal p * (1-G.ofReal p)*X.nd Y^2 - Z.nd (X.seg Y (std p))^2) 0 := by
  have i := ((c.plane.distance d.pl a.pl).integrable.const_mul (1-p))
  have j := ((c.plane.distance d.pl b.pl).integrable.const_mul p)
  have k' := ((c.plane.distance a.pl b.pl).integrable.const_mul (p*(1-p)))
  have e : (∫ z, (l z - ((1-p)*f z+p*g z))^2 ∂c.law) =
      (1-p)*(∫ z, (l z - f z)^2 ∂c.law) + p*(∫ z, (l z - g z)^2 ∂c.law) -
      p*(1-p)*(∫ z, (f z - g z)^2 ∂c.law) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add i j]
    exact Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun z => by simp only; ring))) (integral_sub (i.add j) k')
  have h := HasSt.ofReal G p
  have h' := HasSt.one.sub h
  convert ((((h'.mul (d.nd_sq a s)).add (h.mul (d.nd_sq b s))).sub
    ((h.mul h').mul (a.nd_sq b s))).sub (d.nd_sq (a.seg b s hp) s)) using 1
  rw [e]; ring

end Glint

end Slope
end OAI.NumberTheory.RankCircuits.Collision
