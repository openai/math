/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

variable (R) in
def Fog (X Y : S.V.Flag) := X.d₁ Y / S.V.dim ≺ₐ[R.B] 1

namespace Fog
variable {X Y Z : S.V.Flag}

theorem refl : Fog R X X := by unfold Fog; simp; trop -triggers

theorem symm (h : Fog R X Y) : Fog R Y X := by unfold Fog; rw [Flag.d₁_comm]; exact h

theorem trans (h : Fog R X Y) (k : Fog R Y Z) : Fog R X Z := by
  unfold Fog at *
  trop -triggers only [h,k,X.d₁_triangle Y Z,X.d₁_nonneg Z,S.dim_pos]

theorem move (h : Fog R X Y) (i : S.V.Aut) : Fog R (i.move X) (i.move Y) := by
  rw [Fog,Iso.d₁_move]; exact h
end Fog

variable (R) in
structure Blur (X : S.V.Flag) (u v : C.Line) : Prop where
  left : C.Works u
  right : C.Works v
  fog : Fog R ((C.play S.s u).move X) ((C.play S.s v).move X)

namespace Blur
variable {X : S.V.Flag} {u v w s : C.Line}

theorem refl (a : C.Works u) : Blur R X u u := ⟨a,a,.refl⟩

theorem symm (h : Blur R X u v) : Blur R X v u := ⟨h.right,h.left,h.fog.symm⟩

theorem trans (h : Blur R X u v) (k : Blur R X v w) : Blur R X u w :=
  ⟨h.left,k.right,h.fog.trans k.fog⟩

theorem times (h : Blur R X u v) (a : C.Works w) : Blur R X (w*u) (w*v) where
  left := a.mul h.left
  right := a.mul h.right
  fog := by
    rw [play_mul S.live a h.left,play_mul S.live a h.right,Iso.move_mul,Iso.move_mul]
    exact h.fog.move _

theorem mul (h : Blur R X u v) (k : Blur R X w s) : Blur R X (u*w) (v*s) := by
  apply (k.times h.left).trans
  rw [mul_comm u,mul_comm v]
  exact h.times k.right

theorem prod {f g : ι → C.Line} (h : ∀ i, Blur R X (f i) (g i)) :
    Blur R X (∏ i, f i) (∏ i, g i) := by
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simpa using refl (R:=R) (X:=X) C.works_one
  | @insert i t j k => rw [Finset.prod_insert j, Finset.prod_insert j]; exact (h i).mul k
end Blur

/-- Scalar and pole leakage conditions on a single loop. -/
structure Dim (R : Rotor C S) (X : S.V.Flag) (x : C.Loop) : Prop where
  rest : C.Rest S.s X S.r S.k.f
  dim (b : Bool) : C.fee S.s X (C.basic x b) ≺ₐ[R.B] 1

namespace Dim
variable {X : S.V.Flag} {x y : C.Loop} {z w : Ink}

private theorem two : S.r.Mod ((2:ℕˢ):ℝˢ) ∧ C.G.res ((2:ℕˢ):ℝˢ) = 2 := by
  rw [show ((2:ℕˢ):ℝˢ) = 2 by standardize; norm_num]
  rtrop

private theorem tiny {r b : C.G.R} (d : r ≤ₐ[C.G.res S.r.v] b)
    (n : 0 ≤ r) (m : b ≺ₐ[R.B] 1) : r ≺ₐ[R.B] 1 := by rtrop only [d,n,m]

private theorem fog_bound {Y : S.V.Flag} {b : C.G.R}
    (d : X.d₁ Y / S.V.dim ≤ₐ[C.G.res S.r.v] b)
    (m : b ≺ₐ[R.B] 1) : Fog R X Y :=
  tiny d (div_nonneg (X.d₁_nonneg Y) S.dim_pos.le) m

theorem tone_add (h : Dim R X x) (a : R.Mark z) (b : R.Mark w) :
    Blur R X (C.lamp x (z+w)) (C.lamp x z * C.lamp x w) where
  left := (a.add b).works _
  right := (a.works _).mul (b.works _)
  fog := by
    have e : C.draw x (dye C.E z * dye C.E w) = C.lamp x z * C.lamp x w := by
      standardize; rfl
    have d := h.rest.compare ((a.add b).main.ratio)
      (a.main.ratio.mul b.main.ratio) (by standardize; decide)
      (two (S:=S)).1 ((a.add b).quiet x)
      (by rw [e]; exact (a.quiet x).mul (b.quiet x))
    rw [e,(two (S:=S)).2,←lamp] at d
    apply fog_bound d
    trop -triggers only [h.dim false,h.dim true]

theorem loop_add (h : Dim R X x) (k : Dim R X y) (a : R.Mark z) :
    Blur R X (C.lamp (x+y) z) (C.lamp x z * C.lamp y z) := by
  refine ⟨a.works _,(a.works _).mul (a.works _),?_⟩
  have d := h.rest.binary (two (S:=S)).1 (two (S:=S)).1
    (a.main.ratio.binary (by standardize; decide) x y)
    ((a.quiet _).div ((a.quiet _).mul (a.quiet _)))
  rw [(two (S:=S)).2] at d
  rw [Fog,fee_div S.live (a.works _) ((a.works _).mul (a.works _))]
  suffices C.fee S.s X (C.lamp (x+y) z / (C.lamp x z * C.lamp y z)) ≺ₐ[R.B] 1 from
    by trop -triggers only [this]
  apply tiny d (C.nn ..)
  trop -triggers only [h.dim false,h.dim true,k.dim false,k.dim true]

theorem loop_sub (h : Dim R X (x-y)) (k : Dim R X y) (a : R.Mark z) :
    Blur R X (C.lamp (x-y) z) (C.lamp x z * C.lamp y (-z)) := by
  have u := h.loop_add k a
  rw [show (x-y)+y=x by standardize; simp] at u
  have e := k.tone_add a a.neg
  rw [add_neg_cancel,C.lamp_zero] at e
  have f := e.times (a.works (x-y))
  rw [mul_one,←mul_assoc] at f
  exact f.trans (u.symm.mul (Blur.refl (a.neg.works y)))
