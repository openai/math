module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Cabin
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.SepGap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

lemma clean : P.Clean X.code := (P.clean_X X.j).pow X.m

variable [IsGalois ℚ K]

open Module

lemma fee_U : StepCost P.uu X.lat (X.m * finrank ℚ K * P.μ) := by
  rw [mul_comm (X.m : ℝ), ← Nat.cast_mul]
  refine P.step_of_mult X.clean P.uu_val ?_
  rw [code,mult_comm,(P.X_U _).symm.mult_pow,mult_comm,P.mult_X_U,←pow_mul]

lemma fee_P : StepCost P.pp X.lat
    (X.m * finrank ℚ K * ((p.val:ℝ)^(-(X.j:ℤ)) * Real.log p.val)) := by
  rw [← P.e_mul, ←mul_assoc, mul_assoc (X.m:ℝ) _ (P.e X.j:ℝ),
    mul_comm (X.m:ℝ),←Nat.cast_mul,←Nat.cast_mul]
  refine P.step_of_mult X.clean P.pp_val ?_
  rw [code,mult_comm,(P.X_pi _).symm.mult_pow,mult_comm,P.mult_X_pi,←pow_mul]

lemma link_rack (i) : Linked X.lat (X.rack i) := by
  have h : Linked X.lat X.sep := P.linked_sep ..
  have g := ((X.fee_P.of_link h).pow X.m).1
  have k : P.pp ^ X.m ◉ X.ratio ≤ X.sep := P.ratio_clear ..
  have t := (g.sub le_rfl (P.pp_le _ _) (shift_mono _ (P.sep_ratio ..)) k).shift (P.pp ^ X.m)⁻¹
  rw [shift_inv,shift_inv] at t
  rw [rack]
  split
  · exact Linked.refl _
  split
  · exact h
  · exact h.trans t

lemma link (a) : Linked X.lat (X.berth a) :=
  (X.link_rack _).trans (((X.fee_P.of_link (X.link_rack _)).zpow _).1.symm)

end Cabin
end OAI.NumberTheory.RankCircuits.Square
