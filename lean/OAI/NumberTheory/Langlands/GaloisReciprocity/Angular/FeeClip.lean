module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Operations on clipped fees and coupon algebra
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

variable {S : Static} {X : Screen S} {f : Fee X} {A : Alphabet}
variable {x : X.Flag A} {c d : ℝ}

lemma Clipped.mono (h : Clipped f x c) (hle : c ≤ d) : Clipped f x d :=
  fun R hR => (h R hR).trans (EReal.coe_le_coe hle)

lemma Clipped.scale (h : Clipped f x c) {a : ℝ} (ha : 0 < a) :
    Clipped f (x.scale a) (a * c) := by
  intro R hR
  have eq : (x.scale a).clip (-R) R = (x.clip (-(R/a)) (R/a)).scale a := by
    apply Score2.ext
    funext t
    simp only [Score2.toScore_clip, Score2.toScore_scale, Score.ge_clip, Score.ge_scale _ ha,
      ← neg_div, div_le_div_iff_of_pos_right ha]
  rw [eq, Fee.pay_scale _ _ ha.le, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (h _ (by positivity)) (by positivity)

lemma Windable.scale {p : ℝ → ℝ} (h : Windable f x p) {a : ℝ} (ha : 1 ≤ a) :
    Windable f (x.scale a) (fun r ↦ a * p (a*r)) := by
  intro r hr
  have ha' : 0 < a := one_pos.trans_le ha
  obtain ⟨u, hu, hp⟩ := h (a*r) (one_le_mul_of_one_le_of_one_le ha hr)
  refine ⟨u.scale a, ?_, ?_⟩
  · simpa only [mul_inv, mul_neg, mul_inv_cancel_left₀ ha'.ne', Score2.toScore_scale]
      using hu.scale ha'.le
  · have hz (y : X.Flag A) : (x+y).scale a = x.scale a + y.scale a := by
      apply Score2.ext
      simp only [Score2.toScore_scale, Score2.toScore_add, Score.add_scale]
    rw [Rack.run_scale, ← hz]
    exact hp.scale ha'

lemma Windable.mono {p q : ℝ → ℝ} (h : Windable f x p)
    (hle : ∀ r : ℝ, 1 ≤ r → p r ≤ q r) : Windable f x q := by
  intro r hr
  obtain ⟨u, hu, hp⟩ := h r hr
  exact ⟨_, hu, hp.mono (hle r hr)⟩

lemma run_clip (R : Rack) {B} (p : Port A B) (x : R.Flag A) (a b : ℝ) :
    R.run p (x.clip a b) = (R.run p x).clip a b := by
  apply Score2.ext
  funext t
  simp only [Rack.ge_run, Score2.toScore_clip, Score.ge_clip]
  split_ifs <;> simp

@[simp] lemma clipped_run {B} (p : Port A B) :
    Clipped f (X.run p x) c ↔ Clipped f x c := by
  simp [Clipped, ← run_clip]

@[simp] lemma windable_run {B} (p : Port A B) {price : ℝ → ℝ} :
    Windable f (X.run p x) price ↔ Windable f x price := by
  simp only [Windable, ← Port.bare_trans p, Rack.run_trans, ← Rack.run_add, clipped_run]


noncomputable section

/-- A coupon in the blind register. -/
abbrev Coupon (X : Screen S) := X.Flag finiteKit.unit

/-- A static flag wound with a blind coupon. -/
@[expose] def reel (x : S.Flag A) (u : Coupon X) : X.Flag A :=
  X.play x + X.run (.bare A) u

section

variable (x y : S.Flag A) (u v : Coupon X)

private lemma reel_eq :
    reel x u = X.run (Port.apart_bare (.refl A)).symm.pair (X.adjoin u x) := by
  rw [reel, Screen.run_adjoin, Rack.run_refl]
  exact add_comm ..

lemma reel_add : reel (x+y) (u+v) = reel x u + reel y v := by
  simp only [reel_eq, Screen.adjoin_add, Rack.run_add]

@[simp] lemma reel_zero : reel x (0 : Coupon X) = X.play x := by simp [reel]

@[simp] lemma run_reel {B} (p : Port A B) : X.run p (reel x u) = reel (S.run p x) u := by
  rw [reel, reel, Screen.play_run, Rack.run_add, ← Rack.run_trans, Port.bare_trans]

@[simp] lemma flag_reel {Y : Screen S} (b : Beam X Y) :
    b.flag (reel x u) = reel x (b.flag u) := by
  simp only [reel_eq, Beam.flag_run, Beam.flag_adjoin]

lemma adjoin_reel {B} (y : S.Flag B) :
    X.adjoin (reel x u) y = reel (S.screen.adjoin x y) u := by
  rw [Screen.adjoin, Screen.adjoin, run_reel]
  simpa [Screen.play_run] using! (reel_add (S.run (.left A B) x) (S.run (.right A B) y) u 0).symm

end

variable {K : Sky} {z : Shape K} {F : Surface K S}
    (p : Tiles.Pixel z)
    (x y : p.pane → S.Flag A) (u v : Coupon (F.slot z))

/-- Wind a table of static flags with a coupon. -/
@[expose] def spin (x : p.pane → S.Flag A) (u : Coupon (F.slot z)) :
    (F.slot z).Flag A :=
  p.paint F x + (F.slot z).run (.bare A) u

@[simp] lemma spin_zero : spin p x (0 : Coupon (F.slot z)) = p.paint F x := by simp [spin]

variable (h : F.SlotLaw)
include h

lemma proj_spin (i : p.pane) :
    (p.proj F i).flag (spin p x u) = reel (x i) ((p.proj F i).flag u) := by
  rw [spin, p.proj_add h, p.proj_paint h, Beam.flag_run, reel]

lemma spin_add :
    spin p (fun i ↦ x i + y i) (u+v) = spin p x u + spin p y v := by
  apply p.flag_ext h
  intro i
  simp only [proj_spin _ _ _ h, p.proj_add h, reel_add]

lemma spin_bump (w : S.Flag A) :
    spin p x u + (F.slot z).play w = spin p (fun i ↦ x i + w) u := by
  simpa [p.paint_const h] using (spin_add p x (fun _ ↦ w) u 0 h).symm

lemma run_spin {B} (b : Port A B) :
    (F.slot z).run b (spin p x u) = spin p (fun i ↦ S.run b (x i)) u := by
  apply p.flag_ext h
  intro i
  simp only [proj_spin _ _ _ h, Beam.flag_run, run_reel]

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
