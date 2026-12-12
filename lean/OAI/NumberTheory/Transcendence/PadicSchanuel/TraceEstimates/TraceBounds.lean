module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.JetRankTests
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LayerRanks
import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.TruncatedMatrixRank

/-!
# Trace rank bounds over residue fields

Pass from rank estimates for spaces of jet responses to the bounds for each
individual filtered test, in the active and dormant reductions.
-/

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

variable {r : FilteredTestSystem} {F : Type*} [Field F]

open Module RankBounds

/-- For upper-rank tests (`lower` in the sense of lengths) without output wires.
Fog bound exactly amounts to pin-row tariff. -/
private theorem tariff_bound (r : FilteredTestSystem) {p : Test} (hl : p.lower = true)
    (hne : p ≠ .XTVout) (i : ℕ) :
    (tariff r p i : ℝ) = r.bound false p i := by
  cases p <;> try contradiction
  all_goals simp [bound, tariff, Test.picks, constCount, pinCount, HighPin, high]

private theorem avoids {p : Test} (nt : p ≠ .Top) (hne : p ≠ .XTVout) :
    p.picks .Out = false := by
  cases p <;> try contradiction
  all_goals rfl

/-- No lifts: intrinsic charges suffice. -/
public theorem traceBounds_zeroLifts (ℓ : ThetaLimit r.n → F) (arc : Bool) :
    r.TraceRankBounds arc .fog (r.shape.model ℓ 0)⁻¹.val := by
  intro p nt _ hl i _
  change p.lower = true at hl
  rw [ite_eq_left hl]
  by_cases he : p = .XTVout
  · subst p
    exact Nat.cast_le (α := ℝ) |>.mpr (charge_XTVout ℓ 0 i)
  exact le_trans (Nat.cast_le.mpr (charge_zero ℓ p i (avoids nt he)))
    (tariff_bound r hl he i).le

variable {s : r.JetRankData F (r.R - 1)} {τ : F} {h : r.shape.Lifts F}
  {A : Jet (ThetaLimit r.n) (r.R - 1) F}

/-- Active upper rank bound by controlling screen within active budget
(flare minus fog). -/
private theorem flare_of (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0)
    (arc : Bool) (ℓ : ThetaLimit r.n → F)
    (estimate : ∀ p : Test, p.arc = arc → p.lower = true → p ≠ .XTVout →
      ∀ i (hi : i ≤ r.R - 1),
        (finrank F ((s.trunc hi).screen τ ℓ p) : ℝ) ≤
          r.bound true p i - r.bound false p i) :
    r.TraceRankBounds arc .flare (r.shape.model ℓ h)⁻¹.val := by
  intro p nt harc hl i hi
  change p.lower = true at hl
  rw [ite_eq_left hl]
  by_cases he : p = .XTVout
  · subst p
    exact Nat.cast_le (α := ℝ) |>.mpr (charge_XTVout ℓ h i)
  apply le_trans (Nat.cast_le.mpr (ha.upper ℓ p hτ hi (avoids nt he)))
  rw [Nat.cast_add, tariff_bound r hl he]
  exact le_sub_iff_add_le'.mp (estimate p harc hl he i _)

/-- Common; `VB` estimate uses the condition m=0. -/
public theorem LiftAgreement.flare (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0)
    (ℓ : ThetaLimit r.n → F) (hm : s.m = 0) :
    r.TraceRankBounds false .flare (r.shape.model ℓ h)⁻¹.val := by
  apply flare_of ha hτ
  intro p harc hl he i hi
  cases p <;> try contradiction
  all_goals simp only [bound, ite_true, Bool.false_eq_true, ite_false, one_mul, zero_mul,
    add_zero, add_sub_cancel_left, sub_zero]
  case PI => exact Nat.cast_le.mpr (bound_PI ..)
  case VB => exact_mod_cast (s.trunc hi).bound_VB τ ℓ (by simp [trunc, hm])

/-- ArithmeticArcs; graph estimate via contraction against the arc data. -/
public theorem LiftAgreement.arc (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0)
    {ℓ W} (hg : s.Graph τ ℓ W) :
    r.TraceRankBounds true .flare (r.shape.model ℓ h)⁻¹.val := by
  apply flare_of ha hτ
  intro p harc hl he i hi
  cases p <;> try contradiction
  all_goals simp only [bound, ite_true, Bool.false_eq_true, ite_false, one_mul, zero_mul,
    add_zero, add_sub_cancel_left, sub_zero]
  case VQ => exact_mod_cast (s.trunc hi).bound_VQ τ ℓ
  case PcTN => exact_mod_cast (s.trunc hi).bound_PcTN τ ℓ
  case G =>
    rw [← add_assoc, add_sub_cancel_right]
    have hG := (hg.trunc hi).bound_G hτ
    rw [← Nat.add_assoc, Nat.add_sub_cancel] at hG
    exact_mod_cast hG

/-- Common; lower bounds via unit jet and window spanning. -/
public theorem LiftAgreement.window [Algebra ℚ F] (ha : s.LiftAgreement τ A h) (hτ : τ ≠ 0)
    (hA : Jet.constant A ≠ 0) (ℓ : ThetaLimit r.n → F)
    {x t} (hr : s.Regular τ x t) :
    r.TraceRankBounds false .window (r.shape.model ℓ h)⁻¹.val := by
  intro p nt _ hl i hi
  change p.lower = false at hl
  rw [ite_eq_right (Bool.eq_false_iff.mp hl)]
  have hp : p ≠ .XTVout := by rintro rfl; contradiction
  refine le_trans ?_ (Nat.cast_le.mpr (ha.lower ℓ p hτ hA hi (avoids nt hp)))
  have hi' := Nat.le_sub_one_of_lt hi
  have reg := hr.trunc hi'
  cases p <;> try contradiction
  all_goals simp only [Slot.active, bound, ite_true, one_mul]
  case Pc => exact_mod_cast (s.trunc hi').bound_Pc hτ ℓ
  case V => exact_mod_cast reg.bound_V hτ hi ℓ
  case B => exact_mod_cast reg.bound_B hτ hi ℓ
  case XTV =>
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp (reg.bound_XTV hτ hi ℓ)
  case I =>
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp (reg.bound_I hτ hi ℓ)

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData
