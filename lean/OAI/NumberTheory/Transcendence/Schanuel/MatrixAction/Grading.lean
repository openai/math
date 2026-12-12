module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Spectrum
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Displacement of graded components

Also the specialization of Switchable to states with a lower cap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {A : StateSpace}

lemma StateSpace.Lower.switchable {X : Type} {x : A X} {t : ℝ} (hx : StateSpace.Lower t x) :
    MatrixAction.Switchable x t id := fun _ _ => hx _

namespace MatrixAction

open Circuit CAT StateSpace Filter
open scoped NNReal Topology

variable {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y] {Z : Type} [Alphabet Z]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  [StateSpace.SplitLaw]

lemma bill_splitK_le (x : A (X × Y)) (t : ℝ) (g : Y → ComplexGL Q) :
    T.bill (splitK x) t g ≤ T.bill x t (fun a => g a.2) := by
  let c y := T.bill y t (fun a : X × Y => g a.2)
  suffices c (splitState x) ≤ c x by
    rw [← T.bill_spectator' (splitQ x)]
    exact this
  refine split_preserves (s := {y | c y ≤ c x}) ?_ ?_ ?_ (x := x) (le_refl (c x))
  · exact isClosed_le (T.bill_lipschitz t _).continuous continuous_const
  · rintro y hy z hz s
    change c y ≤ _ at hy
    change c z ≤ _ at hz
    refine (T.bill_chord ..).trans (?_ : (1-s)*c y+s*c z ≤ c x)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr s.2.2))
      (mul_le_mul_of_nonneg_left hz s.2.1)).trans_eq (by ring)
  · intro n y hy
    exact (T.bill_flipPair n y t g).le.trans hy

lemma bill_splitQ_le (x : A (X × Y)) (t : ℝ) (g : X → ComplexGL Q) :
    T.bill (splitQ x) t g ≤ T.bill x t (fun a => g a.1) := by
  have h := T.bill_splitK_le (run (Equiv.prodComm ..) x) t g
  rw [← T.bill_spectator' (splitQ (run (Equiv.prodComm ..) x)), ← splitState,
    split_swap, bill_run, bill_run] at h
  rw [← T.bill_spectator (splitQ x) (splitK x)]
  exact h

lemma fee_splitK_le (x : A (X × Y)) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (splitK x) t w z ≤ T.fee x t w (fun a => z a.2) :=
  T.bill_splitK_le x t (ticket k w z)

lemma fee_splitQ_le (x : A (X × Y)) (t : ℝ) (w : Q → ℂ) (z : X → ℂ) :
    T.fee (splitQ x) t w z ≤ T.fee x t w (fun a => z a.1) :=
  T.bill_splitQ_le x t (ticket k w z)

variable [StateSpace.GradeLaw]

lemma fee_gradeKernel_le (e : X ≃ Y × Z) (x : A X) (t : ℝ) (w : Q → ℂ) (z : Z → ℂ) :
    T.fee (gradeKernel e x) t w z ≤ T.fee x t w (fun a => z (e a).2) := by
  rw [← T.fee_spectator' (gradeQuotient e x), ← grade_pack]
  refine le_of_tendsto ((T.fee_lipschitz t w _).continuous.continuousAt.tendsto.comp
    (tendsto_grade (run e x))) (Eventually.of_forall fun s => ?_)
  rw [Function.comp_apply, gradeStep, fee_spectator']
  exact (T.fee_splitK_le ..).trans ((T.fee_flow (run e x) t Prod.fst s w _).trans_eq (T.fee_run ..))

lemma fee_gradeQuotient_le (e : X ≃ Y × Z) (x : A X) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (gradeQuotient e x) t w z ≤ T.fee x t w (fun a => z (e a).1) := by
  rw [← T.fee_spectator (gradeQuotient e x) (gradeKernel e x), ← grade_pack]
  refine le_of_tendsto ((T.fee_lipschitz t w _).continuous.continuousAt.tendsto.comp
    (tendsto_grade (run e x))) (Eventually.of_forall fun s => ?_)
  rw [Function.comp_apply, gradeStep, fee_spectator]
  conv_lhs =>
    rw [show t = t+s+(-(s:ℝ)) by ring, fee_shift]
  exact (T.fee_splitQ_le ..).trans ((T.fee_flow_add (run e x) t Prod.fst s w
    (Refines.of_comp (g := z))).trans_eq (T.fee_run ..))

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
