module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Profiles
public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Laws of the bank

Basic requirements on angular inputs. These will be recovered from
seed taps and control at the concrete-core level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

open Analysis.Langlands.Square EN MeasureTheory Filter

/-- Laws on the bank (geometry with an angular apartment). -/
class OK (B : Bank) : Prop where
  control : Control B.geo
  split : Split B.geo
  physical (A : L) : B.geo.rate A = Real.log (Nat.card A)
  shade_const (A : AL) (t : ℝ) :
    B.shade A (fun _ => t) = Em.c B.geo A t
  shade_mono (A : AL) {p q} (hp : Reg p) (hq : Reg q) (h : p ≤ᵐ[ω] q) :
    B.shade A p ≤ B.shade A q
  lon_shade (A : AL) {p} (h : Reg p) :
    lon (B.shade A p).state = Real.log (Nat.card A) * ∫ x, p x ∂ω
  dist_shade (A : AL) {p q} (hp : Reg p) (hq : Reg q) :
    dist (B.shade A p) (B.shade A q) ^ 2 =
      Real.log (Nat.card A) * ∫ x, (p x - q x)^2 ∂ω
  shade_prod (A C : AL) {p} (h : Reg p) :
    (B.shade (A.prod C) p).state = (B.shade A p).state ⊗ₑ (B.shade C p).state
  shade_additive (A C : AL) {p} (h : Reg p) (f : A →+ C) :
    Sees (B.shade C p) (B.shade A p).state f
  push_shade (A C : AL) {p} (h : IsTap p) (e : Lab.Gate A.lab C.lab) :
    push e (B.shade A p).state = (B.shade C p).state

attribute [instance] OK.control OK.split
export OK (physical shade_const shade_mono lon_shade dist_shade shade_prod shade_additive push_shade)

variable (B : Bank) [OK B]

lemma hasRate : HasRate B.geo 1 :=
  fun A => by rw [physical, one_mul]

lemma shade_congr (A : AL) {p q} (hp : Reg p) (hq : Reg q) (h : p =ᵐ[ω] q) :
    B.shade A p = B.shade A q := by
  have he : (∫ x, (p x - q x)^2 ∂ω) = ∫ _x : Angle, (0 : ℝ) ∂ω :=
    integral_congr_ae (h.mono fun _ hx => by simp [hx])
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_shade A hp hq, he, integral_zero, mul_zero]

lemma c_le_shade (A : AL) {p} (hp : Reg p) {t} (h : ∀ᵐ x ∂ω, t ≤ p x) :
    Em.c B.geo A t ≤ B.shade A p := by
  rw [← shade_const]
  exact shade_mono A (reg_const _) hp h

lemma shade_le_c (A : AL) {p} (hp : Reg p) {t} (h : ∀ᵐ x ∂ω, p x ≤ t) :
    B.shade A p ≤ Em.c B.geo A t := by
  rw [← shade_const]
  exact shade_mono A hp (reg_const _) h

lemma c_zero_le_screen (A : AL) {s : Cut} (hs : MeasurableSet s) {h : ℝ}
    (hh : 0 ≤ h) : Em.c B.geo A 0 ≤ B.screen A s h :=
  B.c_le_shade A (reg_patch hs h) (Eventually.of_forall <|
    Set.indicator_nonneg fun _ _ => hh)

lemma screen_le_c (A : AL) {s : Cut} (hs : MeasurableSet s) {h : ℝ}
    (hh : 0 ≤ h) : B.screen A s h ≤ Em.c B.geo A h :=
  B.shade_le_c A (reg_patch hs h) (Eventually.of_forall <|
    fun x => by by_cases hx : x ∈ s <;> simp [patch, hx, hh])

lemma screen_mono (A : AL) {s : Cut} (hs : MeasurableSet s) {h k : ℝ}
    (hh : h ≤ k) : B.screen A s h ≤ B.screen A s k :=
  shade_mono A (reg_patch hs h) (reg_patch hs k) (Eventually.of_forall <|
    fun x => by by_cases hx : x ∈ s <;> simp [patch, hx, hh])

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank

