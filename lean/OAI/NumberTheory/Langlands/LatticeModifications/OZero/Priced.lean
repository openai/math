module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler.Count
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Funds

/-!
# Earnings are funded
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable (σ : Sampler D l y) (b : Bank) (U : UFrame I) (T : I → Terrain l y)
  (t : Terrain l y) (q : Gears) (A : Badges) (z : I → Badge → ℕ)
  (Ω : I → ℝ) (h : ∀ i, (T i).venue.Pose A.slots → ℝ) (d : I → Badge → ℝ)

variable {σ b U T t q A z Ω h d} {tight : Bool}

/-- Thus sparse joins and envelope have finite volume. -/
theorem funded (hv : σ.Counted) (reach : Reach U T A z Ω h d)
    (hr : (Terrain.land T t z).Valid U A)
    (anchors : Reanchors b (Terrain.land T t z) A U.f) :
    Funded (earnings σ b U T t q A z Ω h d tight) := by
  intro s
  obtain ⟨H,hH,dur⟩ := reach
  obtain ⟨n,fit⟩ := anchors.fits s.val
  refine ⟨H+H, add_pos hH hH, ?_⟩
  filter_upwards [dur,hv hr n 1 zero_lt_one] with i ok count x hx
  let w := A.withZoom (z i)
  have incl : w.forget.slots ⊆ A.slots := by simp [w]
  have allowed : (T i).Allows w n x :=
    ((bank_iff b T t A z n i x).mpr (fit hx)).1
  have c := (abs_le.mp (count incl x allowed _ _ _ ok.1 hH
    (ok.2.1 x).1 (ok.2.1 x).2 (d i) ok.2.2)).2
  rw [one_mul, sub_le_iff_le_add] at c
  have bd : w.mass * max (h i x) 0 ≤ H * w.mass := by
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left (max_le (ok.2.1 x).2 hH.le) w.mass_pos.le
  rw [gap, inf_bot_eq, rk_bot, sub_zero, add_mul]
  exact c.trans (add_le_add bd bd)

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
