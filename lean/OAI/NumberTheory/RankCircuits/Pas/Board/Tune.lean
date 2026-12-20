/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Core
public import OAI.NumberTheory.RankCircuits.Pas.Board.Fits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
variable {S A : Obj.{0}} {m m' : ℕˢ}

structure Ready (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ) : Prop where
  vol : Vol m
  loads : Loads z
  free : hpFree x z

namespace Ready

variable {x : HP S (HFin m)} {z w : S ⟶ᵢ fixed ℤ}

lemma neg (h : Ready x z) : Ready x (-z) := ⟨h.vol, h.loads.neg, h.free.neg⟩

lemma add (h : Ready x z) (k : Ready x w) : Ready x (z+w) :=
  ⟨h.vol,h.loads.add k.loads,h.free.add k.free⟩

lemma zero (hm : Vol m) (x : HP S (HFin m)) : Ready x 0 := ⟨hm,.zero,.zero x⟩

lemma const (hm : Vol m) (x : HP S (HFin m)) {t : ℤˢ}
    (ht : (t : ℝˢ) ≼ₐ[pasFuel] Igneous.pencilWidth) : Ready x (iconst S t) :=
  ⟨hm,.const ht,.const x t⟩

lemma tick (hm : Vol m) {f : S ⟶ᵢ fixed ℝ} (hf : hpFree x f)
    (hs : ∀ s, f s ≼ₐ[pasFuel] 1) : Ready x (tickMany f) :=
  ⟨hm,loads_tickMany hs,hf.tick⟩


lemma node_raw (h : Ready x z) : LoadsRaw (drive • hpNode x) := (h.vol.node x).driven

lemma matrix [HIdx S] (h : Ready x z) : LoadsMat (hpShift x z) :=
  h.vol.shift x h.loads.raw

end Ready

variable (b : Board S X) (d e : Dial S X)
variable (x : HP S (HFin m)) (z : S ⟶ᵢ fixed ℤ)
set_option synthInstance.maxSize 4096

def Dial.Amity : Prop := ∀ ⦃k l⦄, LoadsRaw k → LoadsRaw l → Commute (d k) (e l)

lemma Dial.Amity.symm {d e : Dial S X} (h : d.Amity e) : e.Amity d :=
  fun _ _ hk hl => (h hl hk).symm

namespace Board

def wheel : X.Aut := b.turn d drive x z
def move : X.Aut := b.synth d drive x z
def glide (f : S ⟶ᵢ fixed ℝ) : X.Aut := b.move d x (tickMany f)

@[legal] theorem legal_wheel : Legal (@wheel G _ C) := by unfold wheel; legal
@[legal] theorem legal_move : Legal (@move G _ C) := by unfold move; legal
@[legal] theorem legal_glide : Legal (@glide G _ C) := by unfold glide; legal


lemma wheel_eq :
    b.wheel d x z =
      (d (drive • hpNode x))⁻¹ * b.shift x (-z) * d (drive • hpNode x) := rfl

lemma move_eq : b.move d x z = d (drive • z) * b.wheel d x z := rfl

/-- Crossing trick to leave only one interpolation matrix acting on
dial-images, not on synthetic images. Thus suitable for relative rebate. -/
lemma move_shift :
    d (drive • hpNode x) * (d (drive • z))⁻¹ * b.move d x z =
      b.shift x (-z) * d (drive • hpNode x) := by
  rw [move_eq,wheel_eq]
  simp [mul_assoc]


open HX.Obj.Iso

lemma semi_hom_inv {a : X.End} {u v : X.Aut} (h : SemiconjBy a u.hom v.hom) :
    SemiconjBy a (u⁻¹).hom (v⁻¹).hom :=
  SemiconjBy.units_inv_right (x := unitsEquiv X u) (y := unitsEquiv X v) h

variable [HIdx S]

structure Fueled : Prop extends b.Covers LoadsMat

/-- The dial works and is compatible with spectator actions
in the indicated ranges. -/
structure Tuned : Prop extends b.Fueled where
  self : d.Amity d
  fits {k l} {P} : LoadsMat P → LoadsRaw k → LoadsRaw l → Fits P k l →
    SemiconjBy (b.seat P) (d k).hom (d l).hom

variable {b d e x z} {w : S ⟶ᵢ fixed ℤ} {y : HP S (HFin m')}

namespace Fueled

variable (hb : b.Fueled)
include hb

lemma shift_seat_of_free (hm : Vol m) (hz : LoadsRaw z) (h : hpFree x z) :
    (b.shift x z).hom = b.seat (hpShift x z) :=
  hb.toCovers.shift (hm.shift _ hz) (hm.shift _ hz.neg) h

lemma shift_seat (hz : Ready x z) :
    (b.shift x z).hom = b.seat (hpShift x z) :=
  hb.shift_seat_of_free hz.vol hz.loads.raw hz.free


lemma slide {P Q R : zMat S} (hp : LoadsMat P) (hq : LoadsMat Q)
    (hr : LoadsMat R) (h : P * Q = R * P) :
    SemiconjBy (b.seat P) (b.seat Q) (b.seat R) := by
  unfold SemiconjBy; rw [← hb.mul hp hq, ← hb.mul hr hp,h]

lemma shift_zero (x : HP S (HFin m)) : b.shift x 0 = 1 := by
  apply hom_injective
  have v : LoadsMat (hpShift x 0) := hpShift_zero x ▸ .one
  rw [hb.toCovers.shift v (by rw [neg_zero]; exact v) (.zero x), hpShift_zero, hb.one, hom_one]

lemma shift_add (hz : Ready x z) (hw : Ready x w) :
    b.shift x (z+w) = b.shift x z * b.shift x w := by
  apply hom_injective
  rw [hb.shift_seat (hz.add hw), hom_mul, hb.shift_seat hz,
    hb.shift_seat hw, ← hb.mul hz.matrix hw.matrix, hpShift_add _ _ _ hw.free]

lemma shift_comm (hz : Ready x z) (hw : Ready y w) (h : hpOrth x y)
    (hx : hpFree x w) (hy : hpFree y z) :
    Commute (b.shift x z) (b.shift y w) := by
  apply hom_injective
  rw [hom_mul,hom_mul,hb.shift_seat hz, hb.shift_seat hw]
  exact hb.slide hz.matrix hw.matrix hw.matrix (h.shift_shift hy hx)


lemma wheel_zero (d : Dial S X) (x : HP S (HFin m)) : b.wheel d x 0 = 1 := by
  rw [wheel_eq,neg_zero,hb.shift_zero,mul_one,inv_mul_cancel]

lemma wheel_add (d : Dial S X) (hz : Ready x z) (hw : Ready x w) :
    b.wheel d x (z+w) = b.wheel d x z * b.wheel d x w := by
  rw [wheel_eq,wheel_eq,wheel_eq,neg_add,hb.shift_add hz.neg hw.neg]
  simp [mul_assoc]

lemma wheel_neg (d : Dial S X) (hz : Ready x z) :
    b.wheel d x (-z) = (b.wheel d x z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hb.wheel_add d hz.neg hz, neg_add_cancel, hb.wheel_zero]

lemma wheel_comm_self (d : Dial S X) (hz : Ready x z) (hw : Ready x w) :
    Commute (b.wheel d x z) (b.wheel d x w) :=
  (hb.wheel_add d hz hw).symm.trans ((congrArg _ (add_comm z w)).trans (hb.wheel_add d hw hz))

end Fueled


namespace Tuned

variable {k : S ⟶ᵢ fixed ℤ}

lemma shift_fire_raw (hd : b.Tuned d) (hm : Vol m) (hz : LoadsRaw z)
    (hf : hpFree x z) (hk : LoadsRaw k) (h : hpFree x k) :
    Commute (b.shift x z) (d k) := by
  apply hom_injective
  rw [hom_mul,hom_mul,hd.toFueled.shift_seat_of_free hm hz hf]
  exact hd.fits (hm.shift x hz) hk hk (h.fits_shift z)

lemma shift_fire (hd : b.Tuned d) (hz : Ready x z) (hk : LoadsRaw k) (h : hpFree x k) :
    Commute (b.shift x z) (d k) :=
  hd.shift_fire_raw hz.vol hz.loads.raw hz.free hk h

lemma wheel_fire (he : b.Tuned e) (ha : d.Amity e)
    (hz : Ready x z) (hk : LoadsRaw k) (h : hpFree x k) :
    Commute (b.wheel d x z) (e k) := by
  have c := ha hz.node_raw hk
  exact (c.inv_left.mul_left (he.shift_fire hz.neg hk h)).mul_left c

lemma move_fire (he : b.Tuned e) (ha : d.Amity e)
    (hz : Ready x z) (hk : LoadsRaw k) (h : hpFree x k) :
    Commute (b.move d x z) (e k) :=
  (ha hz.loads.driven hk).mul_left (he.wheel_fire ha hz hk h)


lemma wheel_comm (hd : b.Tuned d) (he : b.Tuned e) (ha : d.Amity e)
    (hz : Ready x z) (hw : Ready y w) (h : hpOrth x y)
    (hx : hpFree x w) (hy : hpFree y z) :
    Commute (b.wheel d x z) (b.wheel e y w) := by
  have c := (hd.wheel_fire ha.symm hw hz.node_raw (h.symm.node.smul _)).symm
  refine (c.inv_left.mul_left ?_).mul_left c
  have p := he.shift_fire hz.neg hw.node_raw (h.node.smul _)
  exact (p.inv_right.mul_right
    (hd.toFueled.shift_comm hz.neg hw.neg h hx.neg hy.neg)).mul_right p

lemma move_comm (hd : b.Tuned d) (he : b.Tuned e) (ha : d.Amity e)
    (hz : Ready x z) (hw : Ready y w) (h : hpOrth x y)
    (hx : hpFree x w) (hy : hpFree y z) :
    Commute (b.move d x z) (b.move e y w) :=
  (hd.move_fire ha.symm hw hz.loads.driven (hy.smul _)).symm.mul_left
    ((he.wheel_fire ha hz hw.loads.driven (hx.smul _)).mul_right
      (hd.wheel_comm he ha hz hw h hx hy))

lemma move_comm_self (hd : b.Tuned d) (hz : Ready x z) (hw : Ready x w) :
    Commute (b.move d x z) (b.move d x w) :=
  (hd.move_fire hd.self hw hz.loads.driven (hz.free.smul _)).symm.mul_left
    ((hd.wheel_fire hd.self hz hw.loads.driven (hw.free.smul _)).mul_right
      (hd.toFueled.wheel_comm_self d hz hw))


lemma move_rev (hd : b.Tuned d) (hz : Ready x z) :
    b.move d x z = b.wheel d x z * d (drive • z) :=
  (hd.wheel_fire hd.self hz hz.loads.driven (hz.free.smul _)).symm

/-- Thus the additivity defect is the dial's defect on precisely the same input. -/
lemma move_pair (hd : b.Tuned d) (hz : Ready x z) (hw : Ready x w) :
    b.move d x z * b.move d x w =
      b.wheel d x (z+w) * (d (drive • z) * d (drive • w)) := by
  rw [hd.move_rev hz,hd.move_rev hw,mul_assoc,
    (hd.wheel_fire hd.self hw hz.loads.driven (hz.free.smul _)).symm.left_comm,
    hd.toFueled.wheel_add d hz hw,mul_assoc]


lemma fits_wheel [HFinite A] (hd : b.Tuned d) (hz : Ready x z) (hw : Ready x w)
    {p : HP S A} {P : zMat A} (h : hpOrth x p) (hP : LoadsMat P)
    (hf : Fits (hpInf p P) z w) :
    SemiconjBy (b.seat (hpInf p P)) (b.wheel d x z).hom (b.wheel d x w).hom := by
  have hI := hP.inf p
  have c := hd.fits hI hz.node_raw hz.node_raw ((h.symm.node.smul _).fits_inf P)
  rw [wheel_eq,wheel_eq]
  simp only [hom_mul]
  refine ((semi_hom_inv c).mul_right ?_).mul_right c
  rw [hd.toFueled.shift_seat hz.neg,hd.toFueled.shift_seat hw.neg]
  exact hd.toFueled.slide hI hz.neg.matrix hw.neg.matrix (h.shift_inf P hf.neg)

lemma fits_move [HFinite A] (hd : b.Tuned d) (hz : Ready x z) (hw : Ready x w)
    {p : HP S A} {P : zMat A} (h : hpOrth x p) (hP : LoadsMat P)
    (hf : Fits (hpInf p P) z w) :
    SemiconjBy (b.seat (hpInf p P)) (b.move d x z).hom (b.move d x w).hom :=
  (hd.fits (hP.inf p) hz.loads.driven hw.loads.driven (hf.smul _)).mul_right
    (hd.fits_wheel hz hw h hP hf)

end Tuned
end Board
end OAI.NumberTheory.RankCircuits.Pas
