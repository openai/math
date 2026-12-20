module
public import OAI.NumberTheory.RankCircuits.Ukulele.Music

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive)

variable {o : Obs z.main.G} {A : ActiveMat z.E}

private theorem budgets (p : ℝˢ) (h : p / z.main.n ≺ₐ[o.q.v] hiSlot.mu) :
    heightS.Mod p ∧
    ∀ x : ℝˢ, 0 ≤ x → x ≤ (p+1)/z.main.n →
      (x ≺ₐ[o.q.v] hiSlot.mu) ∧ z.main.d.Mod x := by
  constructor
  · trop
  intro x n u
  rw [add_div] at u; trop

/-- Slot compatibility at observation on clearing price budget.
Clear, then both denominator and numerator fit for `run_ver`. -/
theorem soundboard_ver (r : z.scope.Reads o)
    (t : NF.price A / z.main.n ≺ₐ[o.q.v] hiSlot.mu)
    (x : (z.main.X hiSlot).El o) :
    z.soundboard A x = z.main.ver hiSlot (z.mainLift A) x := by
  obtain ⟨h,b⟩ := z.budgets _ t
  have l : z.main.Live hiSlot := by trop only []
  have n : 0 ≤ (z.main.n : ℝˢ) := by trop only []
  have a : z.main.Cheap (z.mainLift A) :=
    (b _ (z.main.price_nonneg _) (div_le_div_of_nonneg_right
      ((z.mainLift_clone.price A).trans (le_add_of_nonneg_right zero_le_one)) n)).2
  let d := z.tuning A
  have c := z.tuning_clears A
  have v := z.main.ok_scalar c.whole
  have s : z.main.ht (z.main.scalar d) ≤ (NF.price A + 1) / z.main.n :=
    (z.main.ht_scalar d).trans (div_le_div_of_nonneg_right c.home n)
  have j : z.main.Cheap (z.main.scalar d) :=
    (b _ (z.main.price_nonneg _) ((z.main.price_le v).trans s)).2
  have w : z.main.ht (z.mainLift (d • A)) ≤ (NF.price A + 1) / z.main.n :=
    div_le_div_of_nonneg_right ((z.mainLift_clone.ht _).trans c.ht) n
  apply (z.tuning_bijective (z.tuned h)).1
  rw [← Hom.mul_apply,(z.soundboard_strike (z.tuned h)).clear c.whole c.integral]
  change z.ukeSpool.run (z.mainLift (d • A)) x =
    z.ukeSpool.run (z.mainLift (NF.scalar _ d)) _
  rw [z.mainLift_clone.scalar,
    show NF.scalar z.main.L d = z.main.scalar d from rfl,
    z.run_ver r (z.mainLift_clone.ok c.integral) (b _ (z.main.ht_nonneg _) w).1,
    z.run_ver r v (b _ (z.main.ht_nonneg _) s).1,
    z.mainLift_clone.smul,z.main.ver_smul l j a,Hom.comp_apply]

abbrev ukulele : z.Ukulele where
  packed := z.soundboard
  legal_packed := z.legal_soundboard
  packed_zero := z.soundboard_zero
  packed_one := z.soundboard_one
  packed_add := z.soundboard_add
  packed_mul := z.soundboard_mul
  packed_eq_ver := z.soundboard_ver
  pilotZ := z.instrument
  legal_pilotZ := z.legal_instrument
  pilotZ_hom := z.instrument_hom

end OAI.NumberTheory.RankCircuits.Archive
