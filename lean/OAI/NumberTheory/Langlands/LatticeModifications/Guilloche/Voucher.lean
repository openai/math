module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Economic voucher

Fraction prescription (two predicates). Formula for a pair.
A numerical criterion ensuring compatibility with specialization
(`Voucher.Specializes.pair`).
We will verify this criterion for realized vouchers (via split quotients
and split subobjects).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
universe u

variable {K : Ac.{u}} [Tensor K]
variable {S T : WireSys K} {A B : K}

/-- Fraction prescription. Inclusion not built in. -/
@[ext] structure Voucher (S : WireSys K) (A : K) where
  ink : S.pred A
  nil : S.pred A

namespace Voucher

def left (a : Voucher S A) (b : Voucher S B) : S.pred (A ⊗ₒ B) :=
  S.ten.cyl B a.ink ⊔ S.ten.lcyl A b.nil

def right (a : Voucher S A) (b : Voucher S B) : S.pred (A ⊗ₒ B) :=
  S.ten.cyl B a.nil ⊔ S.ten.lcyl A b.ink

def pair (a : Voucher S A) (b : Voucher S B) : Voucher S (A ⊗ₒ B) where
  ink := a.left b ⊓ a.right b
  nil := S.ten.cyl B a.nil ⊔ S.ten.lcyl A b.nil

structure Specializes (a : Voucher S A) (s : S.Spec T) (a' : Voucher T A) : Prop where
  ink : s.sp a.ink = a'.ink
  nil : s.sp a.nil = a'.nil

/-- Mass after null quotient. -/
def room (a : Voucher S A) : ℝ := S.mass A - rk a.nil

/-- Net value of vouchers. -/
def worth (a : Voucher S A) : ℝ := rk a.ink - rk a.nil

/-- Expected densities. -/
structure Balanced (a : Voucher S A) (b : Voucher S B) : Prop where
  nil : rk (a.pair b).nil = S.mass (A ⊗ₒ B) - a.room * b.room
  left : rk (a.left b) = rk (a.pair b).nil + a.worth * b.room
  right : rk (a.right b) = rk (a.pair b).nil + a.room * b.worth
  ink : rk (a.pair b).ink = rk (a.pair b).nil + a.worth * b.worth

variable {a : Voucher S A} {b : Voucher S B}
  {a' : Voucher T A} {b' : Voucher T B} {s : S.Spec T}

private theorem mass_sp (s : S.Spec T) (A : K) : T.mass A = S.mass A :=
  (congrArg rk s.sp_top.symm).trans (s.rk_sp ⊤)

lemma Specializes.room (ha : a.Specializes s a') : a'.room = a.room := by
  unfold Voucher.room
  rw [mass_sp s, ← ha.nil, s.rk_sp]

lemma Specializes.worth (ha : a.Specializes s a') : a'.worth = a.worth := by
  unfold Voucher.worth
  rw [← ha.ink, ← ha.nil, s.rk_sp, s.rk_sp]

private theorem monotonic (s : S.Spec T) {p q : S.pred A} (h : p ≤ q) :
    s.sp p ≤ s.sp q := by
  rw [← T.map_aid (s.sp p)]
  exact s.inc _ ((S.map_aid p).trans_le h)

private theorem lcyl_le (s : S.Spec T) (q : S.pred B) :
    T.ten.lcyl A (s.sp q) ≤ s.sp (S.ten.lcyl A q) := by
  unfold TensorPP.lcyl
  rw [← s.sp_cyl]
  exact s.inc _ le_rfl

private theorem strips {p : S.pred A} {q : S.pred B} {p' : T.pred A} {q' : T.pred B}
    (hp : s.sp p = p') (hq : s.sp q = q')
    (rk_eq : rk (S.ten.cyl B p ⊔ S.ten.lcyl A q) = rk (T.ten.cyl B p' ⊔ T.ten.lcyl A q')) :
    s.sp (S.ten.cyl B p ⊔ S.ten.lcyl A q) = T.ten.cyl B p' ⊔ T.ten.lcyl A q' := by
  subst p' q'
  symm
  apply eq_of_le_of_rk_ge _ ((s.rk_sp _).trans rk_eq).le
  exact sup_le ((s.sp_cyl ..).ge.trans (monotonic _ le_sup_left))
    ((lcyl_le ..).trans (monotonic _ le_sup_right))

/-- For realized pairs the expected densities let specialization preserve
all operations used to form a pair of vouchers here. -/
theorem Specializes.pair (ha : a.Specializes s a') (hb : b.Specializes s b')
    (h : a.Balanced b) (h' : a'.Balanced b') :
    (a.pair b).Specializes s (a'.pair b') := by
  have hn : rk (a.pair b).nil = rk (a'.pair b').nil := by
    rw [h.nil, h'.nil, ha.room, hb.room, mass_sp s]
  refine ⟨?_, strips ha.nil hb.nil hn⟩
  have l : rk (a.left b) = rk (a'.left b') := by
    rw [h.left, h'.left, hn, ha.worth, hb.room]
  have r : rk (a.right b) = rk (a'.right b') := by
    rw [h.right, h'.right, hn, ha.room, hb.worth]
  have l' : s.sp (a.left b) = a'.left b' := strips ha.ink hb.nil l
  have r' : s.sp (a.right b) = a'.right b' := strips ha.nil hb.ink r
  apply eq_of_le_of_rk_ge
  · change s.sp (a.left b ⊓ a.right b) ≤ a'.left b' ⊓ a'.right b'
    rw [← l', ← r']
    exact le_inf (monotonic _ inf_le_left) (monotonic _ inf_le_right)
  · rw [s.rk_sp, h.ink, h'.ink, hn, ha.worth, hb.worth]

end Voucher

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
