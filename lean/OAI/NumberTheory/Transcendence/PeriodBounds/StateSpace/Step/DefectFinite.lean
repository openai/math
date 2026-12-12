module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Shift

/-!
# Shifted finite defect — helpers for *Arithmetic estimates* §E.6
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Debt

variable [Digit] [Arena.Facts] {A : Arena}
variable {X : Type} [AddCommGroup X]

open MeasureTheory
open scoped ENNReal

def f (s : ℝ) (x y : A X) : ℝ := Arena.D (A.shift x (-s)) y
abbrev ef (s : ℝ) (x y : A X) : ℝ≥0∞ := ENNReal.ofReal (f s x y)

variable {s : ℝ} {t : Therm}

lemma pos (s : ℝ) (x y : A X) : 0 ≤ f s x y := Arena.defect_nonneg ..

lemma continuous (s : ℝ) : Continuous (fun p : A X × A X => f s p.1 p.2) := by
  have h := (Arena.continuous_defect id).comp (continuous_snd.prodMk
    ((A.isometry_shift (X := X) (-s)).continuous.comp continuous_fst))
  exact h

lemma vanishes (hs : t.width ≤ s) {x y : A X}
    (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    f s x y = 0 :=
  Arena.defect_eq_zero_of_caps _ hy.lower (Arena.Upper.mono (hx.shift (-s)).upper (by
    unfold Therm.width at hs; linarith))

lemma finite_antitone {x y : A X} (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    Antitone (fun s => Arena.D (A.shift x (-s)) y) := by
  intro r s h
  let v := max t.width s
  have e : -s ∈ segment ℝ (-r) (-v) := by
    rw [segment_eq_uIcc]
    exact Set.mem_uIcc_of_ge (neg_le_neg (le_max_right ..)) (neg_le_neg h)
  obtain ⟨a,b,ha,hb,hab,ab⟩ := e
  let z : I := ⟨b,hb,by linarith⟩
  have H := Arena.defect_chord id y y (A.shift x (-r)) (A.shift x (-v)) z
  rw [A.chord_shift, show chord y y z = y by simp, show chord x x z = x by simp,
    show 1 - (z : ℝ) = a by dsimp [z]; linarith,
    show a * -r + z * -v = -s from ab] at H
  change f s x y ≤ a * f r x y + z * f v x y at H
  rw [vanishes (le_max_left ..) hx hy, mul_zero, add_zero] at H
  exact H.trans (mul_le_of_le_one_left (pos ..) (by linarith))

lemma triangle (r s : ℝ) (x y z : A X) :
    ef (r+s) x z ≤ ef r x y + ef s y z := by
  rw [ef, ef, ef, ← ENNReal.ofReal_add (pos ..) (pos ..)]
  apply ENNReal.ofReal_le_ofReal
  unfold f Arena.D
  rw [add_comm (Arena.defect ..), ← Arena.defect_shift id y _ (-s), A.shift_shift, neg_add]
  exact Arena.defect_comp id (AddMonoidHom.id _) z (A.shift y (-s)) _

lemma convex (s : ℝ) (x x' y y' : A X) (z : I) :
    ef s (chord x x' z) (chord y y' z) ≤
      ENNReal.ofReal (1-z) * ef s x y + ENNReal.ofReal z * ef s x' y' := by
  have z₁ : 0 ≤ (z : ℝ) := z.2.1
  have z₂ : 0 ≤ 1 - (z : ℝ) := sub_nonneg.mpr z.2.2
  rw [ef, ef, ef, ← ENNReal.ofReal_mul z₁, ← ENNReal.ofReal_mul z₂,
    ← ENNReal.ofReal_add (mul_nonneg z₂ (pos ..)) (mul_nonneg z₁ (pos ..))]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [(A.isometry_shift _).map_chord]
  exact Arena.defect_chord ..

lemma grade {Q K : Type} [AddCommGroup Q] [AddCommGroup K] {e : X ≃ Q × K}
    (hs : 0 ≤ s) (he : GoodChart e) {x y : A X}
    (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    ef s (Arena.gradeQ e x) (Arena.gradeQ e y) +
      ef s (Arena.gradeK e x) (Arena.gradeK e y) ≤ ef s x y := by
  rw [ef, ef, ← ENNReal.ofReal_add (pos ..) (pos ..)]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [← Arena.gradeQ_shift, ← Arena.gradeK_shift]
  -- As in LimitStates.Grade
  have h : Triangular e e id id id := ⟨fun _ => 0, by simp⟩
  exact Arena.defect_grade he h (Arena.Lower.mono hy.lower (by linarith)) (hx.shift _)

lemma pack {Y : Type} [AddCommGroup Y] (s : ℝ) (x y : A X) (u v : A Y) :
    ef s (x ⊠ u) (y ⊠ v) = ef s x y + ef s u v := by
  rw [ef,ef,ef, ← ENNReal.ofReal_add (pos ..) (pos ..)]
  congr 1
  unfold f
  rw [A.shift_pack]
  exact Arena.defect_pack id id ..

lemma rewire {Y : Type} [AddCommGroup Y] (s : ℝ) (e : X ≃+ Y) (x y : A X) :
    ef s (run e.toEquiv x) (run e.toEquiv y) = ef s x y := by
  unfold ef f Arena.D
  rw [← A.run_shift, Arena.defect_run_target, Arena.defect_run]
  simp
  rfl

lemma shift (s r : ℝ) (x y : A X) :
    ef s (A.shift x r) (A.shift y r) = ef s x y := by
  unfold ef f Arena.D
  rw [A.shift_shift, add_comm, ← A.shift_shift, Arena.defect_shift]

end Debt

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
