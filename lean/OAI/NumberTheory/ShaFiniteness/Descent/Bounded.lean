module

public import OAI.NumberTheory.ShaFiniteness.Descent.Local
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Twist.Zero
import OAI.NumberTheory.ShaFiniteness.Green.Height
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Reduction to arbitrarily large periods

Fixed-period finiteness by Hermite. This is the standard argument
with a Kummer cocycle: divide a coboundary to realize our class by
a cocycle into the torsion grid; the field over which this cocycle
vanishes and all grid points are defined has bounded degree and
ramification confined to bad and period primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC Real Module

open NumberField in
private lemma finite_bounded_rdLog (d : ℕ) (r : ℝ) :
    {K : Amb | ∃ _ : NumberField K, finrank ℚ K ≤ d ∧ rdLog K ≤ r}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (|r| * d))
  apply ((finite_of_discr_bdd ℂ N).image Subtype.val).subset
  rintro K ⟨_,hK,h⟩
  have hlog : log |(discr K : ℝ)| ≤ |r| * d := by
    apply le_trans (div_le_iff₀ (Nat.cast_pos.mpr finrank_pos) |>.mp (h.trans (le_abs_self r)))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (abs_nonneg _)
  rw [log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))] at hlog
  have : |discr K| ≤ N := by exact_mod_cast hlog.trans hN.le
  exact ⟨⟨K,inferInstance⟩,this,rfl⟩


namespace Twist
variable (E : Geo) (m : ℕ) [NeZero m]

private lemma finite_fixed (K : Amb) [NumberField K] :
    {x | ∃ T : Twist E, T.Killed m ∧ T.Defined K 0 ∧ T.toClass = x}.Finite := by
  choose f hf using embC_surjective K
  let code (c : (K →ₐ[ℚ] ℂ) → Grid m) : AutC → Pt :=
    fun g => c (embC K g)
  apply (Set.finite_range (fun c => mkClass E (code c))).subset
  rintro _ ⟨T,hk,hK,rfl⟩
  refine ⟨(fun i => ⟨_,mem_grid.mpr (hk (f i))⟩), congrArg (mkClass E) (funext fun g => ?_)⟩
  change T.coc (f (embC K g)) = T.coc g
  rw [← twist_zero, ← twist_zero]
  exact hK.twist_congr fun x hx => DFunLike.congr_fun (hf _) ⟨x,hx⟩


variable [Pads]

lemma finite_period :
    {x | ∃ T : Twist E, m • T.toClass = 0 ∧ T.toClass = x}.Finite := by
  have hS : {p | ¬ E.Good p}.Finite := cofinite_good E
  let S := hS.toFinset
  have good : ∀ p ∉ S, E.Good p := fun p hp => by
    by_contra h
    exact hp (hS.mem_toFinset.mpr h)
  let cost := (∑ p ∈ S, log p.val) + 7 * log m
  let A (K : Amb) := {x | ∃ T : Twist E, T.Killed m ∧ T.Defined K 0 ∧ T.toClass = x}
  apply ((finite_bounded_rdLog (m^6) cost).biUnion (t := A) (by
    rintro K ⟨_,_⟩
    exact finite_fixed E m K)).subset
  rintro _ ⟨V,hV,rfl⟩
  obtain ⟨T,hTv,k⟩ := V.exists_killed m hV
  exact Set.mem_iUnion₂.mpr ⟨T.splitting m,
    ⟨inferInstance, k.finrank_splitting, k.rdLog_splitting S good⟩,
    T, k, T.defined_splitting m, hTv⟩

end Twist

open Filter

/-- It suffices to exclude arbitrarily large periods m for twists
with cocycle killed by m. -/
theorem reduceToUnbounded [Pads]
    (h : ∀ E : Geo, ∀ᶠ m in atTop, ∀ T : Twist E, T.period = m → ¬T.Killed m) :
    MainStatement := by
  apply reduceToTwists
  intro E
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h E)
  have : NeZero N.factorial := ⟨N.factorial_pos.ne'⟩
  apply (Twist.finite_period E N.factorial).subset
  rintro _ ⟨T,rfl⟩
  have : NeZero T.period := ⟨T.period_pos.ne'⟩
  have lt : T.period < N := by
    by_contra! ge
    obtain ⟨U,hU,k⟩ := T.exists_killed T.period (addOrderOf_nsmul_eq_zero _)
    exact hN _ ge U (congrArg addOrderOf hU) k
  refine ⟨T,?_,rfl⟩
  obtain ⟨n,hn⟩ := Nat.dvd_factorial T.period_pos lt.le
  rw [hn, mul_comm, mul_smul, Twist.period, addOrderOf_nsmul_eq_zero, smul_zero]

end OAI.NumberTheory.ShaFiniteness
