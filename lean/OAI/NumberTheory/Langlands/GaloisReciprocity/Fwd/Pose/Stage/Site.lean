module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Read
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Passive
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-! Window rectangles in a stage. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

/-- Local window site. Usually one (Page,Row); depth positive in samples but
we don't assume it generally. -/
structure Site (_d : Stage) where
  p : Nat.Primes
  r : ℝ

abbrev cell (n : ℕ) (B : Box d.L) := ((d.T n).mark B).cell

namespace Site

variable {d} (s : d.Site) (A B : d.R.Bundle)

abbrev place := d.P.place s.p
abbrev spec := d.P.spec s.p
abbrev red := d.P.reduce s.p 0 s.r
abbrev Eval := s.place.Eval
abbrev Cut := Sb (s.red A.obj)
abbrev sp := d.P.sp s.p 0 s.r A
abbrev cell (n : ℕ) (X : Box d.L) (F : Set d.M) :=
  s.sp (d.base n) (d.cell n X F)
abbrev Reads (n : ℕ) (j) (X Y) := (d.T n).Reads d.U s.p j X Y s.r

theorem mono : Monotone (s.sp A) := (s.spec.spMono ..).monotone

theorem rkSp (X) : rk (s.sp A X) = width 0 s.r * rk X := by
  rw [sp, PrimePlaces.sp, s.spec.rk_sp, d.weight, one_mul]

theorem rk_sp (hr : 0 < s.r) (X) : rk (s.sp A X) = s.r * rk X := by
  rw [s.rkSp, width, sub_zero, max_eq_left hr.le]

theorem loc : s.place.IsLocal (s.red A.obj) := s.place.isLocal_reduce ..

theorem le_of_evals {x y : s.Cut A} (h : ∀ e : s.Eval, e.gap x y ≤ 0) : x ≤ y := by
  apply inf_eq_left.mp
  apply eq_of_le_of_rk_ge inf_le_left
  have k (e : s.Eval) : e.len x.obj = e.len (x ⊓ y).obj :=
    sub_eq_zero.mp (le_antisymm (h e) (e.gap_nonneg (s.loc A) ..))
  rw [rk_window d.P, rk_window d.P, funext k]

theorem gap_cell {n j D E} (g : s.Reads n j D E)
    {F G} (hF : MeasurableSet F) (hG : MeasurableSet G)
    (e : s.Eval)
    (bad : e.len (s.cell n D F ⊓ s.cell n E Gᶜ).obj = 0) :
    e.gap (s.cell n D F) (s.cell n E G) = 0 := by
  let m := (d.T n).lensPair d.P s.p s.r D E
  have eq : Prod.fst ⁻¹' F = F ×ˢ G ∪ F ×ˢ Gᶜ := by
    ext ⟨x,y⟩; simp; tauto
  have k : s.cell n D F = (s.cell n D F ⊓ s.cell n E G) ⊔
      (s.cell n D F ⊓ s.cell n E Gᶜ) := by
    have u := m.cell_union (hF.prod hG) (hF.prod hG.compl)
    rw [← eq, ← m.cell_fst hF, (d.valid n).lensPair_fst g,
      (d.valid n).markAt_cell g.mem g.src g.pos,
      (d.valid n).lensPair_rect g hF hG, (d.valid n).lensPair_rect g hF hG.compl] at u
    exact u
  refine le_antisymm (sub_nonpos.mpr ?_) (e.gap_nonneg (s.loc _) ..)
  have u := eval_sup_le e (s.cell n D F ⊓ s.cell n E G) (s.cell n D F ⊓ s.cell n E Gᶜ)
  rwa [← k, bad, add_zero] at u

end Site

theorem tensor_rect (A B : d.R.Bundle) (X : A.Cut) (Y : B.Cut) :
    X.tensor Y = up A B X ⊓ back A B Y :=
  (Sb.rect_eq_tensor X Y).symm

class Weave : Prop where
  backAt : ∀ {d} (s : Site d) (A B : d.R.Bundle),
    ∃ f : RankHom (s.Cut B) (s.Cut (A.tensor B)),
      (∀ x, f x = s.place.rgt 0 s.r A B x) ∧ f.scale = A.rank
  sp_back : ∀ {d} (s : Site d) (A B : d.R.Bundle) Y,
    s.sp (A.tensor B) (back A B Y) = s.place.rgt 0 s.r A B (s.sp B Y)
  len_left : ∀ {d} (s : Site d) (A B : d.R.Bundle) (e : s.Eval) x,
    e.len (s.place.lft 0 s.r A B x).obj = B.rank * e.len x.obj
  len_right : ∀ {d} (s : Site d) (A B : d.R.Bundle) (e : s.Eval) y,
    e.len (s.place.rgt 0 s.r A B y).obj = A.rank * e.len y.obj
  rk_rect_left : ∀ {d} (s : Site d) (A B : d.R.Bundle) X y,
    rk (s.place.lft 0 s.r A B (s.sp A X) ⊓ s.place.rgt 0 s.r A B y) = rk X * rk y
  rk_rect_right : ∀ {d} (s : Site d) (A B : d.R.Bundle) x Y,
    rk (s.place.lft 0 s.r A B x ⊓ s.place.rgt 0 s.r A B (s.sp B Y)) = rk x * rk Y

namespace Site

variable {d} (s : d.Site) (A B : d.R.Bundle)

section
variable [WindowUp]

abbrev left := upAt d.P s.p 0 s.r A B

theorem left_scale : (s.left A B).scale = B.rank := upAt_scale ..
theorem left_apply (x) : s.left A B x = s.place.lft 0 s.r A B x := upAt_apply ..

theorem sp_up (X) : s.sp (A.tensor B) (up A B X) = s.left A B (s.sp A X) := up_sp ..

end

variable [Weave]

def right := (Weave.backAt s A B).choose

theorem right_scale : (s.right A B).scale = A.rank :=
  (Weave.backAt s A B).choose_spec.2

theorem right_apply (y) : s.right A B y = s.place.rgt 0 s.r A B y :=
  (Weave.backAt s A B).choose_spec.1 y

theorem sp_back (Y) : s.sp (A.tensor B) (back A B Y) = s.right A B (s.sp B Y) := by
  rw [s.right_apply, Weave.sp_back]

theorem len_right (e : s.Eval) (y) : e.len (s.right A B y).obj = A.rank * e.len y.obj := by
  rw [s.right_apply, Weave.len_right]

theorem gap_right (e : s.Eval) (y z) : e.gap (s.right A B y) (s.right A B z) =
    A.rank * e.gap y z := by
  rw [Place.Eval.gap, Place.Eval.gap, ← InfHomClass.map_inf, s.len_right, s.len_right, mul_sub]

variable [WindowUp]

theorem len_left (e : s.Eval) (x) : e.len (s.left A B x).obj = B.rank * e.len x.obj := by
  rw [s.left_apply, Weave.len_left]

theorem gap_left (e : s.Eval) (x z) : e.gap (s.left A B x) (s.left A B z) =
    B.rank * e.gap x z := by
  rw [Place.Eval.gap, Place.Eval.gap, ← InfHomClass.map_inf, s.len_left, s.len_left, mul_sub]

def rect (x : s.Cut A) (y : s.Cut B) : s.Cut (A.tensor B) :=
  s.left A B x ⊓ s.right A B y

theorem rect_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    s.rect A B x y ≤ s.rect A B x' y' :=
  inf_le_inf ((s.left A B).monotone hx) ((s.right A B).monotone hy)

theorem rect_inf (x x' y y') :
    s.rect A B (x ⊓ x') (y ⊓ y') = s.rect A B x y ⊓ s.rect A B x' y' := by
  simp only [rect, InfHomClass.map_inf]; ac_rfl

theorem rk_rect_left (X y) : rk (s.rect A B (s.sp A X) y) = rk X * rk y := by
  rw [rect, s.left_apply, s.right_apply, Weave.rk_rect_left]

theorem rk_rect_right (x Y) : rk (s.rect A B x (s.sp B Y)) = rk x * rk Y := by
  rw [rect, s.left_apply, s.right_apply, Weave.rk_rect_right]

theorem sp_tensor (X : A.Cut) (Y : B.Cut) :
    s.sp (A.tensor B) (X.tensor Y) = s.rect A B (s.sp A X) (s.sp B Y) := by
  apply eq_of_le_of_rk_ge
  · rw [d.tensor_rect, rect, ← s.sp_up, ← s.sp_back]
    exact le_inf (s.mono _ inf_le_left) (s.mono _ inf_le_right)
  · rw [s.rk_rect_right, s.rkSp, s.rkSp, Sb.rk_tensor, mul_assoc]

theorem gap_rect (X y y') :
    gap (s.rect A B (s.sp A X) y) (s.rect A B (s.sp A X) y') = rk X * gap y y' := by
  rw [gap, ← s.rect_inf, inf_idem, s.rk_rect_left, s.rk_rect_left, gap, mul_sub]

theorem rect_sup (X y y') : s.rect A B (s.sp A X) (y ⊔ y') =
    s.rect A B (s.sp A X) y ⊔ s.rect A B (s.sp A X) y' := by
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (s.rect_mono A B le_rfl le_sup_left) (s.rect_mono A B le_rfl le_sup_right)
  · have h := s.gap_rect A B X y y'
    rw [gap_eq, s.rk_rect_left, gap_eq, mul_sub] at h
    rw [s.rk_rect_left]
    linarith

/-- The rectangular error in a fixed-width strip. -/
theorem gap_rect_right (x Y Z) :
    gap (s.rect A B x (s.sp B Y)) (s.rect A B x (s.sp B Z)) ≤ rk x * gap Y Z := by
  rw [gap, ← s.rect_inf, inf_idem, s.rk_rect_right, gap, mul_sub,
    sub_le_sub_iff_left, ← s.rk_rect_right]
  exact rk_mono (s.rect_mono A B le_rfl (le_inf (s.mono _ inf_le_left) (s.mono _ inf_le_right)))

theorem rect_cond_right {x y z}
    (h : ∀ e : s.Eval, e.len x.obj = 0 ∨ e.gap y z = 0) :
    s.rect A B x y ≤ s.right A B z := by
  apply s.le_of_evals
  intro e
  rcases h e with h0 | h0
  · apply (e.gap_mono (s.loc _) inf_le_left le_rfl).trans
    rw [Place.Eval.gap, s.len_left, h0, mul_zero]
    exact sub_nonpos.mpr (e.len_nonneg _)
  · apply (e.gap_mono (s.loc _) inf_le_right le_rfl).trans
    rw [s.gap_right, h0, mul_zero]

theorem rect_cond_left {x y z}
    (h : ∀ e : s.Eval, e.len y.obj = 0 ∨ e.gap x z = 0) :
    s.rect A B x y ≤ s.left A B z := by
  apply s.le_of_evals
  intro e
  rcases h e with h0 | h0
  · apply (e.gap_mono (s.loc _) inf_le_right le_rfl).trans
    rw [Place.Eval.gap, s.len_right, h0, mul_zero]
    exact sub_nonpos.mpr (e.len_nonneg _)
  · apply (e.gap_mono (s.loc _) inf_le_left le_rfl).trans
    rw [s.gap_left, h0, mul_zero]

end Site

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
