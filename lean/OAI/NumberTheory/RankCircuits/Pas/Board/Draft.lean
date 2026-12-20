/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Pass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX.Obj.Iso

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

/-- Conjugacy through dust. -/
def Draft (p u v : X.Aut) : Prop :=
  Dust (p*u).hom (v*p).hom

lemma Draft.comm {p u : X.Aut} (h : Commute p u) : Draft p u u :=
  Dust.of_eq (congrArg _ h)

lemma Draft.mul {p u u' v v' : X.Aut} (h : Draft p u u') (k : Draft p v v') :
    Draft p (u*v) (u'*v') :=
  Dust.chain (a := p.hom) h k

variable {S : Obj.{0}} [HIdx S] {m : ℕˢ}

private lemma shift_slide {p : HP S (HFin volExtra)} {x : HP S (HFin m)}
    (h : hpOrth p x) (hm : m ≤ volExtra) (t r : ℤˢ) :
    (hpShift p (iconst S t) * hpShift x (-(r • hpNode p))) * hpPass p m =
    (hpShift x (-(r • (hpNode p + iconst S t))) * hpShift p (iconst S t)) * hpPass p m := by
  standardize with h hm

  apply h.interpolate_int (fun z => shiftM m (-(r • z))) m hm _ t
  apply IsMahler.mono _ (Nat.le_succ m)
  simpa only [smul_eq_mul, neg_mul,add_zero] using (isMahler_shiftM m).affine (-r) 0

namespace Board

variable {b : Board S X} {d : Dial S X}
variable {x : HP S (HFin m)} {p : HP S (HFin volExtra)} {t : ℤˢ}

/-- Interpolate wheels on another axis (no flag assumptions). -/
lemma Tuned.draft_wheel_mul (hd : b.Tuned d) (hG : G.Mod (Q 1000000))
    (hx : hpOrth p x) (hm : m ≤ volLong)
    (ht : (t:ℝˢ) ≼ₐ[pasFuel] Igneous.shearBase)
    (r : ℤˢ) (hr : (r:ℝˢ) ≼ₐ[pasFuel] 1) :
    Draft (b.shift p (iconst S t))
      (b.wheel d x (r • hpNode p))
      (b.wheel d x (r • (hpNode p + iconst S t))) := by
  have hm' : (m:ℝˢ) ≤ volLong := by exact_mod_cast hm
  have hmV : Vol m := by trop only [hm',vol_volLong]
  have ht' : LoadsRaw (iconst S t) := .const ht
  have hc := hd.shift_fire_raw (x := p) vol_volExtra ht' (.const ..)
    (hmV.node x).driven (hx.node.smul drive)
  refine ((Draft.comm hc.inv_right).mul ?_).mul (Draft.comm hc)

  have hmE : (m:ℝˢ) ≺ₐ[Q 1000000] volExtra := by trop only [hm']
  have hmEE : m ≤ volExtra := by exact_mod_cast (show (m:ℝˢ) ≤ volExtra by trop only [hmE])
  apply hd.toFueled.dust_pass hG p vol_volExtra m hmE
  have hz := (vol_volExtra.node p).raw
  have hi := (hz.smul hr).neg
  have hj := ((hz.add ht').smul hr).neg
  have Ni := hmV.shift x hi
  have Nj := hmV.shift x hj
  have T := vol_volExtra.shift p ht'
  rw [hom_mul,hom_mul,
      hd.toFueled.shift_seat_of_free vol_volExtra ht' (.const ..),
      hd.toFueled.shift_seat_of_free hmV hi ((hx.symm.node.smul r).neg),
      hd.toFueled.shift_seat_of_free hmV hj (((hx.symm.node.add (.const ..)).smul r).neg),
      ← hd.mul T Ni, ← hd.mul Nj T,
      ← hd.mul (T.mul Ni) (vol_volExtra.pass p m),
      ← hd.mul (Nj.mul T) (vol_volExtra.pass p m),
      shift_slide hx hmEE]

lemma Tuned.draft_wheel (hd : b.Tuned d) (hG : G.Mod (Q 1000000))
    (hx : hpOrth p x) (hm : m ≤ volLong)
    (ht : (t:ℝˢ) ≼ₐ[pasFuel] Igneous.shearBase) :
    Draft (b.shift p (iconst S t))
      (b.wheel d x (hpNode p))
      (b.wheel d x (hpNode p + iconst S t)) := by
  simpa only [one_smul] using hd.draft_wheel_mul hG hx hm ht 1 (by push_cast; trop)

end Board
end OAI.NumberTheory.RankCircuits.Pas
