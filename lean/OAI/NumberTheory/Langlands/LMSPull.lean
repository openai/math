module

public import OAI.NumberTheory.Langlands.RowFun.RowFun
public import OAI.NumberTheory.Langlands.LMS.Defs
import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare

/-!
# Pullback of local metric systems

`S.pull F` along a row functor `F`.
We mark this constructor `instance_reducible` so `(S.pull F) A`
and `S (F.row A)` are definitionally equal at instances transparency.

For calculations involving coherence, `F.Over A` is a target row framed over
a source row. The API for such frames is used to prove coherence of the pullback.
-/

namespace OAI.NumberTheory.Langlands
open scoped Ac

section
variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {F : RowFun C D} {A B A' B' W : Row C}

namespace RowFun

@[expose] public section

/-- A framed row over a source row. -/
structure Over (F : RowFun C D) (A : Row C) where
  row : Row D
  iso : row.Iso (F.row A)

@[instance_reducible] def here (F : RowFun C D) (A : Row C) : F.Over A :=
  ⟨_, .refl _⟩

@[instance_reducible] def one (F : RowFun C D) : F.Over 1 :=
  ⟨1, F.unitIso⟩

end

namespace Over

@[expose] public section

variable (a : F.Over A) (b : F.Over B)

theorem same (h : A.Same B) : a.row.Same b.row :=
  a.iso.same.trans ((F.same h).trans b.iso.same.symm)

@[instance_reducible] def sum (h : A.Same B) : F.Over h.sum :=
  ⟨(a.same b h).sum, (a.iso.sum b.iso (a.same b h)).trans (F.sumIso h)⟩

@[instance_reducible] def mul : F.Over (A * B) :=
  ⟨a.row * b.row, (a.iso.mul b.iso).trans (F.mulIso _ _)⟩

/-- Square of isos commutes, with top source and bottom target. -/
def Square (e : A.Iso B) (g : a.row.Iso b.row) : Prop :=
  a.iso.trans (F.rowIso e) = g.trans b.iso

theorem square_here (F : RowFun C D) (e : A.Iso B) :
    (F.here A).Square (F.here B) e (F.rowIso e) :=
  (Row.Iso.refl_trans _).trans (Row.Iso.trans_refl _).symm

end

private def frame (a : F.Over A) : F.toTFun.Frame A.obj a.row.obj :=
  ⟨a.iso.toIsoA⟩

private theorem Square.lifts {a : F.Over A} {b : F.Over B}
    {e : A.Iso B} {g : a.row.Iso b.row} (h : a.Square b e g) :
    a.frame.Lifts b.frame e.hom g.hom :=
  congrArg (fun i : a.row.Iso (F.row B) => i.hom) h

public section

variable (a : F.Over A) (b : F.Over B) (c : F.Over W)

theorem square_sumAssoc (h : A.Same B) (k : B.Same W) :
    ((a.sum b h).sum c (h.sumLeft k)).Square (a.sum (b.sum c k) (h.sumRight k))
      (.sumAssoc h k) (Row.Iso.sumAssoc (a.same b h) (b.same c k)) :=
  Row.Iso.ext (a.frame.lifts_assoc b.frame c.frame)

theorem square_sumComm (h : A.Same B) :
    (a.sum b h).Square (b.sum a h.symm) (.sumComm h) (Row.Iso.sumComm (a.same b h)) :=
  Row.Iso.ext (a.frame.lifts_swap b.frame)

theorem square_mulAssoc :
    ((a.mul b).mul c).Square (a.mul (b.mul c))
      (.mulAssoc ..) (Row.Iso.mulAssoc a.row b.row c.row) :=
  Row.Iso.ext (a.frame.lifts_tAssoc b.frame c.frame)

theorem square_mulComm :
    (a.mul b).Square (b.mul a) (.mulComm ..) (Row.Iso.mulComm a.row b.row) :=
  Row.Iso.ext (a.frame.lifts_tBraid b.frame)

theorem square_oneMul :
    (F.one.mul a).Square a (.oneMul _) (Row.Iso.oneMul a.row) :=
  Row.Iso.ext a.frame.lifts_tLUnit

theorem square_mulOne :
    (a.mul F.one).Square a (.mulOne _) (Row.Iso.mulOne a.row) :=
  Row.Iso.ext a.frame.lifts_tRUnit

theorem square_sumMul (h : A.Same B) :
    ((a.sum b h).mul c).Square ((a.mul c).sum (b.mul c) (h.mul .rfl))
      (.sumMul h W) (Row.Iso.sumMul (a.same b h) c.row) :=
  Row.Iso.ext (a.frame.lifts_tRight_bipIso b.frame c.frame)

theorem square_mulSum (h : B.Same W) :
    (a.mul (b.sum c h)).Square ((a.mul b).sum (a.mul c) ((Row.Same.refl A).mul h))
      (.mulSum A h) (Row.Iso.mulSum a.row (b.same c h)) :=
  Row.Iso.ext (a.frame.lifts_tLeft_bipIso b.frame c.frame)

theorem square_shear_id :
    (a.sum a .rfl).Square (a.sum a .rfl)
      (Row.Iso.shear (.refl A) (aid _)) (Row.Iso.shear (.refl a.row) (aid _)) :=
  Row.Iso.ext a.frame.lifts_aid.shear

variable {a b} {a' : F.Over A'} {b' : F.Over B'}
  {e : A.Iso A'} {f : B.Iso B'} {g : a.row.Iso a'.row} {g' : b.row.Iso b'.row}

theorem Square.sum (p : a.Square a' e g) (q : b.Square b' f g') (h : A.Same B) :
    (a.sum b h).Square (a'.sum b' (h.via e f)) (e.sum f h) (g.sum g' (a.same b h)) :=
  Row.Iso.ext (p.lifts.sum q.lifts)

theorem Square.mul (p : a.Square a' e g) (q : b.Square b' f g') :
    (a.mul b).Square (a'.mul b') (e.mul f) (g.mul g') :=
  Row.Iso.ext (p.lifts.tensor q.lifts)

end

end Over
end RowFun

namespace LMS

variable {b : Bool} {S : LMS D b}

open RowFun.Over

/-- v carries up to u by acting along the frame. -/
private def Carry (a : F.Over A) (u : S (F.row A)) (v : S a.row) : Prop :=
  u = S.act a.iso v

variable {a : F.Over A} {c : F.Over B} {u u' : S (F.row A)} {v v' : S a.row}

private theorem up (F : RowFun C D) (x : S (F.row A)) : Carry (F.here A) x x :=
  (S.act_refl x).symm

private theorem up_one (S : LMS D b) (F : RowFun C D) :
    Carry (S := S) F.one 0 0 :=
  (S.act_zero _).symm

private theorem Carry.eq (p : Carry a u v) (q : Carry a u' v') (h : v = v') : u = u' := by
  subst h
  exact p.trans q.symm

private theorem Carry.act (p : Carry a u v)
    {e : A.Iso B} {g : a.row.Iso c.row} (h : a.Square c e g) :
    Carry c (S.act (F.rowIso e) u) (S.act g v) := by
  unfold Carry at *
  unfold Square at h
  rw [p, ← S.act_trans, h, S.act_trans]

variable {w : S (F.row B)} {z : S c.row}

private theorem Carry.sum (p : Carry a u v) (q : Carry c w z) (h : A.Same B) :
    Carry (a.sum c h) (S.act (F.sumIso h) (S.sum (F.same h) u w))
      (S.sum (a.same c h) v z) := by
  unfold Carry at *
  rw [p, q, ← S.act_sum, ← S.act_trans]
  rfl

private theorem Carry.mul (p : Carry a u v) (q : Carry c w z) :
    Carry (a.mul c) (S.act (F.mulIso A B) (S.mul u w)) (S.mul v z) := by
  unfold Carry at *
  rw [p, q, ← S.act_mul, ← S.act_trans]
  rfl

private def onIso {X Y} (e : Row.Iso X Y) : S X ≃o S Y :=
  OrderIso.ofHomInv
    ⟨S.act e, S.act_mono e⟩ ⟨S.act e.symm, S.act_mono e.symm⟩
    (by ext; simp [← S.act_trans]) (by ext; simp [← S.act_trans])

private theorem Carry.gap (p : Carry a u v) (q : Carry a u' v') :
    gap u u' = gap v v' := by
  have h : S.act a.iso (v ⊓ v') = _ := map_inf (onIso a.iso) v v'
  change _ = S.act a.iso v ⊓ S.act a.iso v' at h
  unfold Carry at *
  rw [p, q, Langlands.gap, Langlands.gap, ← h, S.rk_act, S.rk_act]

end LMS
end

universe u

namespace LMS

open RowFun.Over
variable {C D : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {b : Bool} (S : LMS D b) (F : RowFun C D)

/-- Pullback along a row functor. -/
@[instance_reducible, expose] public def pull : LMS C b where
  Pt A := S (F.row A)
  complete h A := S.complete h _
  cat h A := S.cat h _
  mass _ := S.mass _
  rk_zero _ := S.rk_zero _
  act e := S.act (F.rowIso e)
  sum h x y := S.act (F.sumIso h) (S.sum (F.same h) x y)
  mul x y := S.act (F.mulIso _ _) (S.mul x y)
  act_refl x := by simp
  act_trans e f x := by simp [S.act_trans]
  act_zero _ := S.act_zero _
  act_sum e f h x y := by
    exact (((up F x).sum (up F y) h).act ((square_here F e).sum (square_here F f) h)).eq
      ((up F _).sum (up F _) _) (S.act_sum _ _ _ _ _)
  act_sumAssoc h k x y z := by
    exact ((((up F x).sum (up F y) h).sum (up F z) _).act (square_sumAssoc ..)).eq
      ((up F x).sum ((up F y).sum (up F z) k) _) (S.act_sumAssoc ..)
  act_sumComm h x y := by
    exact (((up F x).sum (up F y) h).act (square_sumComm ..)).eq
      ((up F y).sum (up F x) _) (S.act_sumComm ..)
  sum_zero_zero h := by simp
  act_mul e f x y := by
    exact (((up F x).mul (up F y)).act ((square_here F e).mul (square_here F f))).eq
      ((up F _).mul (up F _)) (S.act_mul ..)
  act_mulAssoc x y z := by
    exact ((((up F x).mul (up F y)).mul (up F z)).act (square_mulAssoc ..)).eq
      ((up F x).mul ((up F y).mul (up F z))) (S.act_mulAssoc ..)
  act_mulComm x y := by
    exact (((up F x).mul (up F y)).act (square_mulComm ..)).eq
      ((up F y).mul (up F x)) (S.act_mulComm ..)
  act_oneMul x := by
    exact (((up_one S F).mul (up F x)).act (square_oneMul _)).eq (up F x) (S.act_oneMul x)
  act_mulOne x := by
    exact (((up F x).mul (up_one S F)).act (square_mulOne _)).eq (up F x) (S.act_mulOne x)
  act_sumMul h x y z := by
    exact ((((up F x).sum (up F y) h).mul (up F z)).act (square_sumMul ..)).eq
      (((up F x).mul (up F z)).sum ((up F y).mul (up F z)) _) (S.act_sumMul ..)
  act_mulSum h x y z := by
    exact (((up F x).mul ((up F y).sum (up F z) h)).act (square_mulSum ..)).eq
      (((up F x).mul (up F y)).sum ((up F x).mul (up F z)) _) (S.act_mulSum ..)
  mul_zero_zero _ _ := by simp
  rk_act _ := S.rk_act _
  act_shift _ := S.act_shift _
  act_mono _ := S.act_mono _
  rk_sum h x y := by simpa using S.rk_sum (F.same h) x y
  sum_shift h x y t := by rw [S.sum_shift, S.act_shift]
  sum_sup h x x' y y' := by
    rw [S.sum_sup]
    exact map_sup (onIso (F.sumIso h)) _ _
  rk_mul x y := by rw [S.rk_act, S.rk_mul]
  shift_mul x y t := by rw [S.shift_mul, S.act_shift]
  mul_sup_left {A B} x x' y := by
    rw [S.mul_sup_left]
    exact map_sup (onIso (F.mulIso A B)) _ _
  sum_interval h _ _ _ z hz hz' := by
    let e := onIso (S := S) (F.sumIso h)
    obtain ⟨t, ht⟩ := S.sum_interval (F.same h) (e.le_symm_apply.mpr hz) (e.symm_apply_le.mpr hz')
    exact ⟨t, (e.apply_symm_apply z).symm.trans (congrArg e ht)⟩
  gap_shear x y := by
    have p := (up F x).sum (up F y) .rfl
    rw [(p.act (square_shear_id _)).gap p]
    exact S.gap_shear x y

public section

theorem pull_Pt (A : Row C) : ((S.pull F) A) = S (F.row A) := rfl
theorem pull_act {A B} (e : Row.Iso A B) (x : (S.pull F) A) :
    (S.pull F).act e x = S.act (F.rowIso e) x := rfl
theorem pull_sum {A B} (h : Row.Same A B) (x : (S.pull F) A) (y : (S.pull F) B) :
    (S.pull F).sum h x y = S.act (F.sumIso h) (S.sum (F.same h) x y) := rfl
theorem pull_mul {A B} (x : (S.pull F) A) (y : (S.pull F) B) :
    (S.pull F).mul x y = S.act (F.mulIso A B) (S.mul x y) := rfl

instance {S : LMS D} [S.Cone] : (S.pull F).Cone :=
  ⟨fun _ => Cone.btc (S := S) _⟩

end
end LMS
end OAI.NumberTheory.Langlands
