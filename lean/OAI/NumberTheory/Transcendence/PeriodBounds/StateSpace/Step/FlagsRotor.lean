module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsDifference
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.ActionEdge
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close

/-!
# Comparator approximations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

lemma cofinal_pull {ι κ : Type} [Finite κ] (f : κ → ι) :
    Tendsto (fun B : DigitBand ι => B.pull f) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨n,h⟩ := C.eventually_radial.exists
  exact (eventually_ge_atTop (radial n)).mono fun _ k i => (h i).trans (k (f i))

variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [AmbientSpace.GradeBaseFacts] [GradeFacts] [CodeFacts] [ActionFacts]

section

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tends (x y : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (Arena.lowOut (x.restrict B) (y.restrict B))) atTop
      (𝓝 (whirl x y).gradeQ.val) ∧
    Tendsto (fun B => AmbientSpace.embed t (Arena.highOut (x.restrict B) (y.restrict B))) atTop
      (𝓝 (whirl x y).gradeK.val) := by
  have h := (tendsto_restrict (whirl x y)).comp (cofinal_pull (Sum.elim id id))
  rw [val_gradeQ, val_gradeK]
  exact ⟨((AmbientSpace.lipschitz_gradeQ.continuous.tendsto _).comp h).congr
          (fun B => (readout x y B).1),
    ((AmbientSpace.lipschitz_gradeK.continuous.tendsto _).comp h).congr
          (fun B => (readout x y B).2)⟩

lemma whirl_low (x y : StateSpace A t ι) : x.lowOut y = (whirl x y).gradeQ := by
  unfold lowOut
  have h := ((tends x y).1.comp tendsto_radial).mono_left AmbientSpace.filt_le
  erw [(AmbientSpace.holds_of_tendsto h).form]
  exact ext (val_ofVal (gradeQ _).property)

lemma whirl_high (x y : StateSpace A t ι) : x.highOut y = (whirl x y).gradeK := by
  unfold highOut
  have h := ((tends x y).2.comp tendsto_radial).mono_left AmbientSpace.filt_le
  erw [(AmbientSpace.holds_of_tendsto h).form]
  exact ext (val_ofVal (gradeK _).property)

end

section

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma sq_out (x y x' y' : StateSpace A t ι) :
    dist (x.lowOut y) (x'.lowOut y') ^ 2 +
      dist (x.highOut y) (x'.highOut y') ^ 2 ≤
      dist x x' ^ 2 + dist y y' ^ 2 := by
  classical
  cases nonempty_fintype ι
  rw [whirl_low, whirl_low, whirl_high, whirl_high]
  exact (sq_grade ..).trans (by rw [whirl, whirl, (isometry_act det_ne).dist_eq, sq_tensor])

lemma tendsto_lowOut (x y : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (Arena.lowOut (x.restrict B) (y.restrict B)))
      atTop (𝓝 (x.lowOut y).val) := by
  classical
  cases nonempty_fintype ι
  rw [whirl_low]; exact (tends x y).1

lemma localized_lowOut {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.lowOut y).Localized := by
  classical
  cases nonempty_fintype ι
  rw [whirl_low]
  exact localized_gradeQ (localized_act (localized_tensor hx hy) det_ne)

lemma tendsto_highOut (x y : StateSpace A t ι) :
    Tendsto (fun B => AmbientSpace.embed t (Arena.highOut (x.restrict B) (y.restrict B)))
      atTop (𝓝 (x.highOut y).val) := by
  classical
  cases nonempty_fintype ι
  rw [whirl_high]; exact (tends x y).2

lemma localized_highOut {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.highOut y).Localized := by
  classical
  cases nonempty_fintype ι
  rw [whirl_high]
  exact localized_gradeK (localized_act (localized_tensor hx hy) det_ne)

end

variable [ActionEdgeFacts]

lemma out_rate [Digit] {ι : Type} [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x y : StateSpace A t ι}, x.Close a S → y.Close a S →
      (x.lowOut y).Close b S ∧ (x.highOut y).Close b S ∧
      ∀ {n}, b.Ready S n → ∀ {B}, radial n ≤ B →
        dist (x.lowOut y).val
          (AmbientSpace.embed t (Arena.lowOut (x.restrict B) (y.restrict B))) ≤
          b.fee n ∧
        dist (x.highOut y).val
          (AmbientSpace.embed t (Arena.highOut (x.restrict B) (y.restrict B))) ≤
          b.fee n := by
  classical
  cases nonempty_fintype ι
  obtain ⟨b,h⟩ := ActionEdgeFacts.compact w (a+a) (s := {diffMat ι ℝ})
    (by rintro _ rfl; exact det_ne) isCompact_singleton
  refine ⟨b + b, ?_⟩
  intro A _ _ t hw S x y hx hy
  have u : (whirl x y).Close b S := h hw (close_tensor hx hy) _ rfl
  have le : b ≤ b+b := Bond.add_left ..
  rw [whirl_low, whirl_high]
  refine ⟨close_gradeQ (u.mono le), close_gradeK (u.mono le), fun {n} hn {B} Bn => ?_⟩
  have d := close_dist u (Bond.ready_add.mp hn).1 (B := twice B) (fun _ => Bn _)
  rw [← (readout x y B).1, ← (readout x y B).2, val_gradeQ, val_gradeK]
  rw [two_mul] at d
  have p := d.trans (Bond.fee_add ..)
  exact ⟨(AmbientSpace.lipschitz_gradeQ.dist_le_mul ..).trans (by rwa [NNReal.coe_one, one_mul]),
    (AmbientSpace.lipschitz_gradeK.dist_le_mul ..).trans (by rwa [NNReal.coe_one, one_mul])⟩

end Rotor

theorem ComparatorRateLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [AmbientSpace.GradeBaseFacts] [GradeFacts] [CodeFacts] [ActionFacts] [ActionEdgeFacts] : ComparatorRateLaw where
  out_rate := Rotor.out_rate

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
