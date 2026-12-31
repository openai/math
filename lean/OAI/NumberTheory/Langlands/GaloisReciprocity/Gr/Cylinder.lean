module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.WarpBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousZoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassIncrement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Warp cylinder lemmas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open scoped Ac

namespace Cylinder

open CategoryTheory.Langlands

variable {R : Arith} (Z : R.Bundle) (v : R.Place) {X Y : R.C} {a b c d : ℝ}

private abbrev e (X) (a b) :
    IsoA (v.reduce a b (Z.obj ⊗ₒ X)) ((tLeft Z.obj) (v.reduce a b X)) :=
  tAssoc Z.obj X (v.window a b)

def wet (x : Sb (v.reduce a b X)) : Sb (v.reduce a b (Z.obj ⊗ₒ X)) :=
  (tAssoc Z.obj X (v.window a b)).inv.push ((tLeft Z.obj).sub x)

theorem wet_top :
    wet Z v (⊤ : Sb (v.reduce a b X)) = ⊤ := by
  change (e Z v X a b).symm.sub ((tLeft Z.obj).sub ⊤) = _
  rw [AF.sub_top, map_top]

private theorem sq (x : Sb (v.reduce a b X)) :
    (e Z v X a b).hom.push (wet Z v x) = (tLeft Z.obj).sub x := by
  change (e Z v X a b).hom.push ((e Z v X a b).inv.push _) = _
  rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

private theorem cov {f : Mor (v.reduce a b X) (v.reduce c d Y)}
    {g : Mor (v.reduce a b (Z.obj ⊗ₒ X)) (v.reduce c d (Z.obj ⊗ₒ Y))}
    (h : g ≫ₐ (e Z v Y c d).hom = (e Z v X a b).hom ≫ₐ (tLeft Z.obj).map f)
    (x : Sb (v.reduce a b X)) :
    g.push (wet Z v x) = wet Z v (f.push x) := by
  apply (e Z v Y c d).hom_monic.push_injective
  rw [← Mor.seq_push, h, Mor.seq_push, sq, sq, (R.exact_left _).sub_push]

theorem wet_push (f : Mor X Y) (x : Sb (v.reduce a b X)) :
    ((v.reduce a b).map (Z.obj ◁ₐ f)).push (wet Z v x) =
      wet Z v (((v.reduce a b).map f).push x) :=
  cov Z v (tAssoc_nat₂ ..) _

theorem wet_slide (x : Sb (v.reduce a b X)) :
    (v.slide a b c d _).push (wet Z v x) =
      wet Z v ((v.slide a b c d _).push x) :=
  cov Z v (tAssoc_nat₃ ..) _

theorem wet_sub (a b : ℝ) (x : Sb X) :
    wet Z v ((v.reduce a b).sub x) = (v.reduce a b).sub ((tLeft Z.obj).sub x) := by
  rw [← x.range_incl, (R.exact_left _).rightExact.sub_range,
    (v.reduce_rightExact ..).sub_range, (v.reduce_rightExact ..).sub_range,
    ← Mor.push_top, ← wet_push, wet_top, Mor.push_top]
  rfl

theorem wet_translate (h : width a b = width c d) (x : Sb (v.reduce a b X)) :
    (v.translate h _) (wet Z v x) = wet Z v ((v.translate h _) x) := by
  obtain ⟨x, rfl⟩ := v.reduce_surjective a b X x
  rw [wet_sub, v.translate_sub, v.translate_sub, wet_sub]

private theorem fit {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    [Ranked L] [Ranked M] {f : L → M} {k : ℝ}
    (r : ∀ x, rk (f x) = k * rk x) (s : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (t : f ⊤ = ⊤) :
    Fit k f where
  rank := r
  mass := by simpa only [t] using r ⊤
  gap x y := by rw [gap_eq, gap_eq, ← s, r, r, mul_sub]

theorem wet_fit [R.Coherent] [R.Complete] (X) (a b) :
    Fit Z.rank (fun x : Sb (v.reduce a b X) => wet Z v x) := by
  have he := R.exact_left Z.obj
  refine fit ?_ ?_ (wet_top Z v)
  · intro x
    rw [rk_sb, rk_sb]
    change R.deg ((e Z v X a b).inv.push _).obj = _
    rw [R.deg_push_of_monic (e ..).inv_monic,
      ← R.deg_iso (he.leftExact.objComp_isIso x).iso]
    change R.deg (Z.obj ⊗ₒ x.obj) = _
    rw [R.deg_tensor, IsTorsion.rk_eq x.obj, mul_zero, add_zero, Z.rank_eq_rk]
  · intro x y
    change (e Z v X a b).inv.push ((tLeft _).sub _) = _
    rw [he.rightExact.sub_sup, Mor.push_sup]
    rfl

variable (A B : R.Bundle)

def dry (x : A.Cut) : (Z.tensor A).Cut := (tLeft Z.gen).sub x

theorem dry_fit [R.Coherent] [R.Complete] : Fit Z.rank (dry Z A) := by
  have he := R.exact_leftG Z.gen
  change Fit Z.rank (fun x : Sb A.gen => (tLeft Z.gen).sub x)
  refine fit ?_ he.rightExact.sub_sup (AF.sub_top _)
  intro x
  change R.rank ((tLeft _).sub x).obj = _
  rw [← R.rank_iso (he.leftExact.objComp_isIso x).iso]
  exact R.rank_tensor ..

theorem dry_push (f : Mor A.obj B.obj) (x : A.Cut) :
    ((Z.tensor A).map (Z.tensor B) (Z.obj ◁ₐ f)).push (dry Z A x) =
      dry Z B ((A.map B f).push x) := by
  rw [Bundle.map_tensor, Bundle.map_aid]
  exact ((R.exact_leftG _).sub_push _ _).symm

theorem dry_sp (s : Specialization v) [s.Good] (x : A.Cut) (a b) :
    s.sp a b (Z.tensor A) (dry Z A x) = wet Z v (s.sp a b A x) := by
  simpa only [Sb.top_tensor] using! s.sp_top_tensor a b Z A x

theorem dry_degree (hz : Z.Neutral) (hr : 0 < Z.rank) (A : R.Bundle) (x : A.Cut) :
    ↑Z.rank * A.d x ≤ (Z.tensor A).d (dry Z A x) := by
  by_cases hx : A.d x = ⊥
  · rw [hx, EReal.coe_mul_bot_of_pos hr]
    exact bot_le
  have e := EReal.coe_toReal (A.d_ne_top _) hx
  rw [← e, ← EReal.coe_mul]
  exact Bundle.le_d_tLeft hz e.le

end Cylinder

namespace Cylinder

open Mixed

variable {C : Base} [C.R.Coherent] [C.R.Complete]
  [∀ p, (C.P.spec p).Good]

private abbrev atZoom (s : Spindle C.R) (t : ℝ) : View C :=
  ⟨s, zoomFactor t, Real.exp_pos _⟩

private theorem atZoom_warp [Avg.HubAPI] [NeutralTensor C.R]
    (hp : Palettes.Ready C.pal {⊥}) (s : Spindle C.R) (t : ℝ) :
    ∃ e : Warp (atZoom s t), (atZoom s t).Good → e.Good := by
  let v := atZoom s t
  let Z := s.X (Real.exp t)
  let e : Warp v := {
    s := s.zoom t Z
    dry w := dry Z (v.T w)
    wet w p _ _ := wet Z (C.prime p)
    map _ _ := (tLeft Z.obj).map
    dry_mono w := (dry_fit Z (v.T w)).mono
    dry_bot w := (dry_fit Z (v.T w)).bot
    dry_top w := (dry_fit Z (v.T w)).top
    map_id w := (tLeft Z.obj).map_aid _
    map_seq _ _ _ := (tLeft Z.obj).map_seq
    push_dry w u := dry_push Z (v.T w) (v.T u)
    push_wet _ _ f p _ _ := wet_push Z (C.prime p) f
    slide _ p _ _ _ _ _ _ := wet_slide Z (C.prime p)
    translate _ p := wet_translate Z (C.prime p)
    sp_dry w x p := dry_sp Z (C.P.place p) (v.T w) (C.P.spec p) x
    rad p u w _ _ := by
      change (tLeft Z.obj).map (s.rad _ _ (Finsupp.single p (v.q*w - v.q*u))) =
        (tLeft Z.obj).map (s.rad _ _ (v.q • _))
      rw [Finsupp.smul_single, smul_eq_mul, mul_sub]
  }

  refine ⟨e, fun (hs : v.Good) => ?_⟩
  have n := hs.valid.shaft.node (Real.exp_pos t).le
  have hz : Z.Neutral := n.neutral
  have hr : Z.rank = Real.exp t := n.rank.trans (one_mul _)
  have hc : v.c = Z.rank := by rw [hr]; simp [v, View.c, zoomFactor, Real.exp_neg]
  show @Warp.Good _ _ _ v e
  refine {
    good := hs
    valid := hs.valid.zoom hp hz hr
    dry w := by rw [hc]; exact dry_fit Z (v.T w)
    wet w p a b := by rw [hc]; exact wet_fit Z (C.prime p) (v.T w).obj a b
    fee w x := by
      rw [View.cost, hc, mul_neg, neg_neg]
      exact dry_degree Z hz (hr.symm ▸ Real.exp_pos t) (v.T w) x
    box {w} _ D := ?_
  }
  have ph : v.physical D = (Glass.zoom t).box D := by
    have sh : (Glass.zoom t).shift = -Real.log v.q := by
      change Real.log 1 - Real.log v.q = _
      simp
    rw [View.physical, Glass.box, sh]
    rfl
  change dry Z (v.T w) (s.slot _ ⊥ (v.physical D).profile) =
    dry Z (v.T w) (s.slot _ ⊥ ((Glass.zoom t).read D.profile))
  rw [Glass.read_box, ph]

theorem warp [Avg.HubAPI] [NeutralTensor C.R] (hp : Palettes.Ready C.pal {⊥}) (v : View C) :
    ∃ e : Warp v, v.Good → e.Good := by
  rcases v with ⟨s, q, hq⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = zoomFactor t :=
    ⟨-Real.log q, by simp [zoomFactor, Real.exp_log hq]⟩
  exact atZoom_warp hp s t

end Cylinder

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
