module
import OAI.Probability.Langlands.Call
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
import OAI.NumberTheory.Langlands.Ribbon.Tie.TieLift
public import OAI.NumberTheory.Langlands.Ribbon.Tie.Wave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon.Tie

open Probability.Langlands
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {J : Ribbon R.B} {X Y Z P A B D E : R.B} {x y z p : ℝ}
  (a : J.Tie X x A) (b : J.Tie Y y B) (d : J.Tie Z z D) (e : J.Tie P p E)

lemma wave_budget {f : Mor (R.gen X) (R.gen Y)} {t : R.Twist}
    (h : Bundle.Budget X Y f t) :
    Bundle.Budget A B (a.wave b f) t := by
  have free {X Y : R.B} (g : Mor X Y) :
      Bundle.Budget X Y (R.gen.map g) 0 := Bundle.Integral.budget ⟨g, rfl⟩
  have k := (free a.iso.hom).seq ((h.tensor (free (J.change x y))).seq (free b.iso.inv))
  rw [zero_add, add_zero, add_zero] at k
  exact k

variable [SlopeTensor R] (v : R.Place) [v.Central]

def wet (f : Mor (v.atL X) (v.atL Y)) : Mor (v.atL A) (v.atL B) :=
  v.atL.map a.iso.hom ≫ₐ f ⊗ₐ v.atL.map (J.change x y) ≫ₐ v.atL.map b.iso.inv

private abbrev current : Drift (C := R.B) (Tensor.onStamp v.L) :=
  Drift.strict v.atL.map v.atL.map_aid v.atL.map_seq (fun _ _ => v.atL_tensor_map ..)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

lemma wet_map (f : Mor X Y) :
    a.wet b v (v.atL.map f) = v.atL.map (a.nor b f) := a.over_map b (current v) f

lemma wet_add (f g) :
    a.wet b v (f+g) = a.wet b v f + a.wet b v g := a.over_add b (current v) f g

lemma wet_seq (h : x = y) (f g) :
    a.wet d v (f ≫ₐ g) = a.wet b v f ≫ₐ b.wet d v g := a.over_seq b d (current v) h f g

lemma wet_pair (hx : x = z) (hy : y = p) (f g) :
    (a.pair b).wet (d.pair e) v (f ⊗ₐ g) = a.wet d v f ⊗ₐ b.wet e v g :=
  a.over_pair b d e (current v) hx hy f g

lemma wet_bound {f t} (h : v.HasBound f t) : v.HasBound (a.wet b v f) t := by
  have k := (v.hasBound_atL a.iso.hom).seq
    ((h.tensor (v.hasBound_atL (J.change x y))).seq (v.hasBound_atL b.iso.inv))
  rw [zero_add, add_zero, add_zero] at k
  exact k

lemma shower {W : Set R.Place} (hv : v ∈ W)
    (f : Mor (C := R.boundCat W) X Y) :
    a.wet b v ((v.showT hv).map f) = v.showing A B (a.wave b f.val) := by
  let j := (R.bound W).incl
  let h := v.showT hv
  change _ = h.map (j.map a.iso.hom ≫ₐ f ⊗ₐ j.map (J.change x y) ≫ₐ j.map b.iso.inv)
  erw [h.map_seq, h.map_seq]
  have e : h.map (f ⊗ₐ j.map (J.change x y)) = h.map f ⊗ₐ h.map (j.map (J.change x y)) :=
    v.showing_tensor (v.visible_of_inBounds hv f.property)
      (v.visible_of_inBounds hv (j.map (J.change x y)).property)
  erw [e]
  dsimp only [h, j]
  erw [v.showT_incl, v.showT_incl, v.showT_incl]
  rfl


open _root_.MeasureTheory

set_option backward.isDefEq.respectTransparency.types false in
lemma wet_call [LocalSingAPI R] (w : v.Eval) (h : x = y) (f) (t) :
    v.singCall w (a.wet b v f) t =
      Bundle.rank (J.obj x) * v.singCall w f t := by
  subst y
  unfold wet
  rw [J.change_self, v.atL.map_aid]
  erw [LocalSingAPI.singCall_iso_left _ _ _ (v.atL.iso a.iso) (s := 0),
    LocalSingAPI.singCall_iso _ _ _ (v.atL.iso b.iso).symm (s := 0), sub_zero, sub_zero]
  · unfold Place.singCall
    erw [LocalSingAPI.singLaw_tensor, LocalSingAPI.singLaw_aid, Measure.conv_comm,
      Measure.conv_smul_left, Measure.dirac_zero_conv, callPayoff_smul_measure,
      ENNReal.toReal_ofReal (R.rank_nonneg _)]
    rfl
  all_goals try rw [neg_zero]
  all_goals exact v.hasBound_atL _

end OAI.NumberTheory.Langlands.Ribbon.Tie
