module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.NegligibleErrors

/-!
# A tiny scalar drops to the bottom

 Using G10 speed/error estimate on an arbitrary pair in a lineup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

variable {Ω I : Type}

lemma Firm.one (u : Ultrafilter Ω) [Fintype I] [DecidableEq I] :
    Firm u 1 (fun _ => (1 : Matrix I I ℂ)) :=
  ⟨zero_le_one, .of_forall fun _ => ⟨isUnit_one, fun i j => by
    simp only [inv_one, one_apply]; split <;> simp⟩⟩

variable [Digit] [FullBand.Scalars] [Lens] [Direct]
  [StateSpace.ComplexFacts] [StateSpace.ActBlockLaw] [StateSpace.TensorFacts]
  {B : Batch Ω} [B.VanishingBatch] {t : Therm}

namespace Station.Pitched

variable {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

lemma pin_off (h : S.Pitched P σ)
    {i j} (hi : Grid.In S.N i) (hj : Grid.In S.N j)
    {z : UltraGerm B.U ℂ} (nz : z ≠ 0)
    {D : ℝ} (lt : nonnegativeSpeed σ < D) (s : S.K.Bound z (-D)) :
    pin z (S.W.node i) ≤ S.W.node j := by
  induction z using Germ.inductionOn with
  | _ z =>
    change pin (seqGerm _ z) _ ≤ _
    have small := (S.K.bound_seqGerm z _).mp s
    let g := fun ω => link (z ω • (1 : Matrix Unit Unit ℂ))
    have un (ω) : IsUnit (g ω) := unit_link _
    have pos : 0 < D := (le_max_right _ _).trans_lt lt
    have one := Firm.one (I := Unit ⊕ Unit) B.U
    have firm : Firm B.U 1 g := by
      refine ⟨zero_le_one, ?_⟩
      filter_upwards [small, S.K.grows.eventually (eventually_ge_atTop 0)] with ω hz hp
      have t := hz.trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) hp))
      have inv : (g ω)⁻¹ = link (-(z ω • (1 : Matrix Unit Unit ℂ))) :=
        inv_eq_right_inv (by unfold g; rw [← link_add]; simp [link])
      refine ⟨un ω, ?_⟩
      rw [inv]; rintro (_|_) (_|_) <;> simp [link,g,t]
    let X : S.AdaptedOrientations (Unit ⊕ Unit) :=
      ⟨_, fun
        | .plus => Sum.elim (fun _ => i.1) (fun _ => j.1)
        | .minus => Sum.elim (fun _ => i.2) (fun _ => j.2),
        one.clear _, by
          rintro (_|_) (_|_)
          exact hi.1
          exact hj.1
          exact hi.2
          exact hj.2⟩
    have total : X.total = (S.W.node i).ctensor (S.W.node j) := by
      rw [AdaptedOrientations.total, tableau, show X.frame = 1 from rfl, wire_one,
        lineup, cfamily_sum,cfamily_unit,cfamily_unit]
      rfl
    have eq := h.out X (D := D) (by simpa [nonnegativeSpeed] using lt) one firm one (by
      filter_upwards [small] with ω e
      have t := (Real.exp_pos (-D * S.K.height ω)).le
      rintro (_|_) (_|_) <;> simp [-neg_mul,g,link,e,t])
    have f : matrixGerm B.U g = link (seqGerm B.U z • 1) := by
      simp [g,link,flicker_fromBlocks,matrixGerm_smul,matrixGerm_one,matrixGerm_zero]
    change X.total.wire g = X.total.wire 1 at eq
    rw [total,wire_one,← jack_flicker (isUnit_flicker.mpr (.of_forall un)), f] at eq
    exact (connects_iff (mat_smul_unit nz isUnit_one)).mp eq

end Station.Pitched
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

theorem DisplacementContinuity.of_prerequisites [FullBand.Scalars] [FullBand.Lens] [Direct]
    [StateSpace.TensorFacts] [StateSpace.ComplexFacts] [StateSpace.ActBlockLaw] : DisplacementContinuity := by
  refine ⟨inferInstance, ?_⟩
  intro _ _ _ _ _ _ _ _ p _ _ _ X T D g h lt fa fg fh close
  exact ⟨p.result X (fg.2.mono fun _ e => e.1),
    p.result X (fh.2.mono fun _ e => e.1),
    p.blink X lt fa fg fh close,
    p.out X lt fa fg fh close⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
