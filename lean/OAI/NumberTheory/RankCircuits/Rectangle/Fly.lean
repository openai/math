/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth Params

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

variable [HotPage z]
variable {s : Slot} {p : HPrime} {m n o : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) (hn : z.Valid n)

include hs hp hm

theorem changeY_self : z.changeY s p m m = Hom.id _ :=
  z.fly_one hs hp hm

include hn

theorem changeY_fly (ho : z.Valid o) {A} (h : z.Sub s p n o) (j : z.Flies s p m n A) :
    (z.changeY s p n o).comp (z.fly s p m n A) = z.fly s p m o A := by
  rw [changeY, ← z.fly_mul hs hp hm hn ho h j, one_mulL]

theorem fly_changeY (ho : z.Valid o) {A} (h : z.Flies s p n o A) (j : z.Sub s p m n) :
    (z.fly s p n o A).comp (z.changeY s p m n) = z.fly s p m o A := by
  rw [changeY, ← z.fly_mul hs hp hm hn ho h j, mul_oneL]

theorem changeY_comp (ho : z.Valid o) (h : z.Sub s p m n) (j : z.Sub s p n o) :
    (z.changeY s p n o).comp (z.changeY s p m n) = z.changeY s p m o :=
  z.changeY_fly hs hp hm hn ho j h

theorem fly_zero [FlightPage z] : z.fly s p m n 0 = 0 := by
  have h := z.flies_zero s p m n
  have e := z.fly_add hs hp hm hn h h
  rw [show (0:z.localMat p)+0=0 by standardize; simp] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)


theorem fly_neg [FlightPage z] {A} (h : z.Flies s p m n A) :
    z.fly s p m n (-A) = -z.fly s p m n A := by
  rw [eq_neg_iff_add_eq_zero, ← z.fly_add hs hp hm hn (z.flies_neg h) h,
    show -A+A=0 by standardize; simp, z.fly_zero hs hp hm hn]


omit hn in
theorem brY_one : z.brY s p m m 1 = Hom.id _ := by
  rw [brY, atPrime_one]; exact z.fly_one hs hp hm

theorem brY_zero [FlightPage z] : z.brY s p m n 0 = 0 := by
  rw [brY, atPrime_zero]; exact z.fly_zero hs hp hm hn

theorem brY_add {A B} (h : z.FliesB s p m n A) (j : z.FliesB s p m n B) :
    z.brY s p m n (A+B) = z.brY s p m n A + z.brY s p m n B := by
  rw [brY, atPrime_add]; exact z.fly_add hs hp hm hn h j

theorem brY_neg [FlightPage z] {A} (h : z.FliesB s p m n A) :
    z.brY s p m n (-A) = -z.brY s p m n A := by
  rw [brY, atPrime_neg]; exact z.fly_neg hs hp hm hn h

theorem brY_mul (ho : z.Valid o) {A B} (h : z.FliesB s p n o A) (j : z.FliesB s p m n B) :
    z.brY s p m o (A*B) = (z.brY s p n o A).comp (z.brY s p m n B) := by
  rw [brY, atPrime_mul]; exact z.fly_mul hs hp hm hn ho h j

theorem radY_brY {A} (h : z.FliesB s p m n A) (a) :
    (z.radY s p n a).comp (z.brY s p m n A) =
      (z.brY s p m n A).comp (z.radY s p m a) :=
  z.radY_fly hs hp hm hn h _

theorem resY_brY {t A} (ht : t ≤ s) (h : z.FliesB s p m n A) :
    (z.resY s t p n).comp (z.brY s p m n A) =
      (z.brY t p m n A).comp (z.resY s t p m) :=
  z.resY_fly hs ht hp hm hn h


omit hn in
theorem verY_one : z.verY s p m m 1 = Hom.id _ := by
  rw [verY, vertical_one]; exact z.fly_one hs hp hm

theorem verY_zero [FlightPage z] : z.verY s p m n 0 = 0 := by
  rw [verY, vertical_zero]; exact z.fly_zero hs hp hm hn

theorem verY_add {A B} (h : z.FliesV s p m n A) (j : z.FliesV s p m n B) :
    z.verY s p m n (A+B) = z.verY s p m n A + z.verY s p m n B := by
  rw [verY, vertical_add]; exact z.fly_add hs hp hm hn h j

theorem verY_neg [FlightPage z] {A} (h : z.FliesV s p m n A) :
    z.verY s p m n (-A) = -z.verY s p m n A := by
  rw [verY, vertical_neg]; exact z.fly_neg hs hp hm hn h

theorem verY_mul (ho : z.Valid o) {A B} (h : z.FliesV s p n o A) (j : z.FliesV s p m n B) :
    z.verY s p m o (A*B) = (z.verY s p n o A).comp (z.verY s p m n B) := by
  rw [verY, vertical_mul]; exact z.fly_mul hs hp hm hn ho h j

theorem radY_verY {A} (h : z.FliesV s p m n A) (a) :
    (z.radY s p n a).comp (z.verY s p m n A) =
      (z.verY s p m n A).comp (z.radY s p m a) :=
  z.radY_fly hs hp hm hn h _

theorem resY_verY {t A} (ht : t ≤ s) (h : z.FliesV s p m n A) :
    (z.resY s t p n).comp (z.verY s p m n A) =
      (z.verY t p m n A).comp (z.resY s t p m) :=
  z.resY_fly hs ht hp hm hn h


variable [FlightPage z]

theorem powY_fly {A} (h : z.Flies s p m n A) (e) :
    (z.powY s p n e).comp (z.fly s p m n A) =
      (z.fly s p m n A).comp (z.powY s p m e) := by
  unfold powY verY
  rw [← z.fly_mul hs hp hm hn hn (z.flies_pow _ _ _ _) h,
    ← z.fly_mul hs hp hm hm hn h (z.flies_pow _ _ _ _), powComm]


omit hn

theorem radY_powY (e a) :
    (z.radY s p m a).comp (z.powY s p m e) =
      (z.powY s p m e).comp (z.radY s p m a) :=
  z.radY_verY hs hp hm hm (z.flies_pow ..) _

theorem resY_powY {t} (ht : t ≤ s) (e) :
    (z.resY s t p m).comp (z.powY s p m e) =
      (z.powY t p m e).comp (z.resY s t p m) :=
  z.resY_verY hs hp hm hm ht (z.flies_pow ..)

omit [FlightPage z] in
theorem powY_zero : z.powY s p m 0 = Hom.id _ := by
  rw [powY, show ((0 : ℕˢ) : ℤˢ) = 0 by standardize; simp, powMat_zero]
  exact z.verY_one hs hp hm

theorem powY_add (e d) :
    z.powY s p m (e+d) = (z.powY s p m e).comp (z.powY s p m d) := by
  rw [powY, show ((e+d : ℕˢ) : ℤˢ) = e+(d:ℤˢ) by standardize; simp, powMat_add]
  exact z.verY_mul hs hp hm hm hm (z.flies_pow ..) (z.flies_pow ..)

theorem verY_twist {e} (hv : z.Valid (m.twist e)) :
    (z.verY s p m (m.twist e) (z.powMat p e)).Bijective := by
  have h := z.flies_twist s p m e
  have j := z.flies_twist_neg s p m e
  apply Hom.bijective_of_inverse (z.verY s p (m.twist e) m (z.powMat p (-e)))

  · intro x
    rw [← Hom.comp_apply, ← z.verY_mul hs hp hm hv hm j h, ← powMat_add,
      neg_add_cancel, powMat_zero, z.verY_one hs hp hm, Hom.id_apply]
  · intro y
    rw [← Hom.comp_apply, ← z.verY_mul hs hp hv hm hv h j, ← powMat_add,
      add_neg_cancel, powMat_zero, z.verY_one hs hp hv, Hom.id_apply]

omit [HotPage z] hs hp hm in
theorem sub_twist (s p m) (e : ℕˢ) : z.Sub s p (m.twist e) m :=
  z.sub_shape (by simp) (by rw [Mode.shift_twist]; standardize; simp) s p

theorem range_powY {e : ℕˢ} (hv : z.Valid (m.twist e)) :
    (z.powY s p m e).range = (z.changeY s p (m.twist e) m).range := by
  have eq : _ = z.powY s p m e :=
    z.changeY_fly hs hp hm hv hm (z.sub_twist ..) (z.flies_twist ..)
  change (z.changeY s p (m.twist e) m).comp
    (z.verY s p m (m.twist e) (z.powMat p e)) = _ at eq
  rw [← eq, Hom.range, Hom.image_comp, Hom.image_top,
    (z.verY_twist hs hp hm hv).2.range, Hom.image_top]


theorem dim_powY {e : ℕˢ} (he : z.d.Mod (z.load e)) :
    (z.powY s p m e).range.dim = z.unit * (z.B * z.G.res s.mu - z.G.res (z.fare p e * s.nu)) := by
  have hv := hm.twist he
  rw [z.range_powY hs hp hm hv, z.dim_changeY_mass hs hp hv hm (z.sub_twist ..),
    z.cost_twist_mass hs hp hm he]
  ring

end Plates
end OAI.NumberTheory.RankCircuits.Square
