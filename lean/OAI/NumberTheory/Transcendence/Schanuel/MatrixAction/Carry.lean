module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LowerBound
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Grading

/-!
# Proving the peel and carry estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {F : Type} [Alphabet F] [Fintype F] [DecidableEq F]

private theorem matched_le {x : A X} (hx : Lower 0 x)
    {w : F → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1) {z : X → ℂ} {B : ℝ} (hz : ∀ a, ‖z a‖ ≤ B) :
    T.fee x 0 w z ≤ 2 * B := by
  rw [T.fee_matched hx.switchable w Refines.id 1]
  exact (T.fee_le_pay _ _ hw).trans (T.pay_anchor_le hz)

/-- Price with entropy estimate. -/
theorem pay_lower_le {x : A X} (hx : Lower 0 x)
    {z : X → ℂ} {B : ℝ} (hz : ∀ a, ‖z a‖ ≤ B) :
    T.pay x z ≤ 2 * B + 2 * √(shannon z) :=
  T.pay_le fun hw => (T.fee_rise x zero_le_one _ z).trans (by
    simpa using add_le_add_left (T.matched_le hx hw hz) (2 * √(shannon z)))

open OAI.NumberTheory.Transcendence.Arith

/-- Uniform bound for the price of any bounded gaussian integer query. -/
def carryPrice (B : ℝ) : ℝ :=
  2 * B + 2 * √(Real.log {z | z ∈ gaussian ∧ ‖z‖ ≤ B}.ncard)

theorem pay_carry {x : A X} (hx : Lower 0 x)
    {z : X → ℂ} (hz : ∀ a, z a ∈ gaussian) {B : ℝ} (hz' : ∀ a, ‖z a‖ ≤ B) :
    T.pay x z ≤ carryPrice B := by
  refine (T.pay_lower_le hx hz').trans ?_
  unfold carryPrice
  gcongr
  refine (shannon_le_range z).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast (Set.ncard_pos (Set.finite_range z)).mpr (Set.range_nonempty z)
  · apply Nat.cast_le.mpr
    refine Set.ncard_le_ncard ?_ (finite_gaussian B)
    rintro _ ⟨a,rfl⟩
    exact ⟨hz a, hz' a⟩

variable [StateSpace.Facts]
open Filter

theorem peel : T.Peel where
  q e x z := T.pay_le fun hw => (T.fee_gradeQuotient_le ..).trans (T.fee_le_pay _ _ hw)
  k {X Q K} _ _ _ e x hx z v c hv := by
    apply T.pay_le
    intro F _ _ _ w hw
    rw [← T.fee_spectator' (gradeQuotient e x), ← grade_pack]
    refine le_of_tendsto ((T.fee_lipschitz 1 w _).continuous.continuousAt.tendsto.comp
      (tendsto_grade (run e x))) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    rw [Function.comp_apply, gradeStep, fee_spectator']
    let u (p : Q × K) := v p.1
    let t (p : Q × K) := z p.2 + v p.1
    refine (T.fee_splitK_le ..).trans ?_
    rw [show (fun p : Q × K => z p.2) = t - u by ext p; simp [t,u]]
    refine (T.fee_sub ..).trans (add_le_add ?_ ?_)
    · refine (T.fee_flow (run e x) 1 Prod.fst s w t).trans ?_
      rw [fee_run]
      exact T.fee_le_pay _ _ hw
    · refine (T.fee_ghost_mono _ (show (1:ℝ) ≤ 0 + s by rw [zero_add]; exact_mod_cast hs) w u).trans ?_
      exact (T.fee_flow_add (run e x) 0 Prod.fst s w (Refines.of_comp (g := v))).trans
        (T.matched_le (hx.run e) hw (fun p => hv p.1))

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
