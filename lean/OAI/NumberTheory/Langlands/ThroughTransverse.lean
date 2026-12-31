module

public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.TensorPP.PPPull
import OAI.NumberTheory.Langlands.Wires.Running.BurrowBound
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.PPLengthBasic
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.OfCategoryRank

/-!
# Transverse projections on through windows

A transverse projection with rank-one spectator on passive wires gives
sharp MDS simultaneously for arbitrary empty-support cuts on through windows
of arbitrary sizes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Transverse

variable {C D : Ac.{0}} [Tensor C] [Tensor D]

lemma Projects.tf {X Y W : C} {r : C → ℝ} {f : Mor (X ⊗ₒ W) Y} {y : ℝ}
    (h : Projects r f y 0)
    (F : TFun C D) {s : D → ℝ} (hs : ∀ Z, s (F Z) = r Z)
    {V : D} (e : IsoA (F Y) V) :
    Projects s ((F.mul _ _).hom ≫ₐ F.map f ≫ₐ e.hom) y 0 := by
  rw [projects_iff_image]
  intro Q T L he p η hb
  have he' : Eval r (T.pull F) (L.pull F.toAF) := by
    refine ⟨he.mono.pull _, ?_⟩
    intro B A a
    change Q.pred (F A) at a
    change L (Q.map (F.mul A B).hom (T.cyl (F B) a)) = L a * r B
    rw [L.map_iso_hom, he.cyl, hs]
  have hb' : Balanced r (T.pull F) (L.pull F.toAF) (X := X) p y η := by
    intro B a
    rw [T.pull_rect]
    change Q.pred (F B) at a
    change L (Q.map (F.mul _ _).hom (T.rect a p)) ≤ L a * y + η * r B
    rw [L.map_iso_hom, ← hs B]
    exact hb _ _
  have hi := h.image he' hb'
  rw [mul_zero] at hi
  rw [mul_zero, hs, Q.map_seq, Q.map_seq, L.map_iso_hom]
  exact hi

end Transverse

namespace Wires.Running

open Transverse Depths

section
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable [ExtensionKit.{0,0}] {W : Wires N C} [W.Rich]
variable {S : Store} (R : W.Running S) {X Y Z : N} {d : ℝ}

lemma profile_project (f : Mor (X ⊗ₒ Z) Y)
    (hf : Projects W.rank f (W.rank Y) 0) (hz : W.rank Z = 1)
    {p : Sb (W.eval d X)} (hp : R.SupportsSb ⊥ p)
    (s : ℝ) :
    (len C).profile (((W.eval d).map f).push (R.cyl Z p)).obj s =
      min ((len C).profile p.obj s) (W.rank Y) := by
  have := W.depthBounded
  refine R.burrow_profile p hz _ ?_ s
  intro u t hu ht
  have he : Eval W.rank (R.tpp d) ((W.eval d).ppLength (len C)) :=
    ⟨(W.eval d).ppLength_mono _, fun _ _ p => R.sb_cyl _ p⟩
  have hl : R.SupportsSb ⊥ (lower u p) := by
    intro m n h
    rw [moveSb_lower, moveSb_lower, hp h]
  let a := (len C).profile p.obj u
  have hb : Balanced W.rank (R.tpp d) ((W.eval d).ppLength (len C)) (X := X)
      (burrow t (lower u p)) (W.rank Y) (t * max (a - W.rank Y) 0) := by
    intro B q
    change Sb (W.eval d B) at q
    have b := R.bound_burrow hl t q
    rw [profile_lower _ hu le_rfl, add_zero] at b
    refine b.trans ?_
    change (len C).h q.obj t * a ≤
      (len C) q.obj * W.rank Y + t * max (a - W.rank Y) 0 * W.rank B
    have h1 := mul_le_mul_of_nonneg_right ((len C).h_le q.obj t) (W.rank_nonneg Y)
    have hq := ((len C).h_sub q t).trans (W.h_eval_le ..)
    rw [max_eq_left ht.le] at hq
    have h2 : (len C).h q.obj t * (a - W.rank Y) ≤
        t * W.rank B * max (a - W.rank Y) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ 0) ((len C).h_nonneg ..)).trans
        (mul_le_mul_of_nonneg_right hq (le_max_right ..))
    linear_combination h1 + h2
  have h := hf he hb
  rw [mul_zero, add_zero, hz, mul_one] at h
  rw [← Mor.pull_bot]
  exact h

end

variable {N C : Ac.{0}} [Tensor N] [Abel C] [TauDepth C] [Measured C] [Abel C.op]
variable [ExtensionKit.{0,0}] {W : Wires N C} [W.Rich]
variable {S : Store} [DirectedStore S] (R : W.Running S) {X Y Z : N} {d : ℝ}

theorem cyl_op (p : Sb (W.eval d X)) (Z : N) :
    R.op.cyl (X := X.op) Z.op p.op = (R.cyl Z p).op := by
  obtain ⟨f,rfl⟩ := W.column p
  erw [cyl_range, Sb.op_range, R.op.cyl_ker (X := X.op) (Y := X.op), Sb.op_range]
  rfl

theorem moveSb_op (p : Sb (W.eval d X)) (m : S.Move) :
    R.op.moveSb (X := X.op) m p.op = (R.moveSb m p).op := by
  obtain ⟨f,rfl⟩ := W.column p
  erw [moveSb_range, Sb.op_range, R.op.moveSb_ker (X := X.op) (Y := X.op), Sb.op_range]
  rfl

theorem supportsSb_op {p : Sb (W.eval d X)} {r} (h : R.SupportsSb r p) :
    R.op.SupportsSb (X := X.op) r p.op := by
  intro m n e
  erw [R.moveSb_op p, R.moveSb_op p, h e]

lemma profile_project_quot (f : Mor Y (X ⊗ₒ Z))
    (hf : Projects W.op.rank (X := X.op) (W := Z.op) (Z := Y.op) f.op (W.rank Y) 0)
    (hz : W.rank Z = 1)
    {p : Sb (W.eval d X)} (hp : R.SupportsSb ⊥ p)
    (s : ℝ) :
    (len C).profile ((W.eval d).map f ≫ₐ (R.cyl Z p).proj).range.obj s =
      min ((len C).profile p.quot s) (W.rank Y) := by
  rw [← profile_op_push, ← profile_op_obj p, ← R.cyl_op p]
  exact R.op.profile_project (X := X.op) (Y := Y.op) (Z := Z.op) f.op hf hz (R.supportsSb_op hp) s

end Wires.Running
end OAI.NumberTheory.Langlands
