module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Capacity of a shade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set
open Analysis.Langlands.Square MeasureTheory Filter

variable {p : Profile}

lemma integrable_square (hp : Reg p) : Integrable (fun x => (p x)^2) ω := by
  have h := (hp.mono_exponent (p := 2) le_top).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using h

lemma integrable_cost (hp : Reg p) (δ : ℝ) :
    Integrable (fun x => p x + δ * (p x)^2) ω :=
  (hp.integrable le_top).add ((integrable_square hp).const_mul δ)

namespace Bank

variable (B : Bank) [B.OK] (A : AL)

lemma cap_shade (hp : Reg p) (δ : ℝ) :
    cap δ (B.shade A p) =
      Real.log (Nat.card A) * ∫ x, (p x + δ * (p x)^2) ∂ω := by
  have d := OK.dist_shade (B := B) A hp (reg_const 0)
  rw [shade_const, ← Em.dist_state, Em.state_c, anchor_zero] at d
  simp only [sub_zero] at d
  rw [cap, cost, lon_shade A hp, d, integral_add (hp.integrable le_top)
    ((integrable_square hp).const_mul δ), integral_const_mul]
  ring

lemma cap_screen {s : Cut} (hs : MeasurableSet s) (h δ : ℝ) :
    cap δ (B.screen A s h) = Real.log (Nat.card A) * (ω.real s * (h + δ * h^2)) := by
  rw [screen, cap_shade B A (reg_patch hs h)]
  congr 1
  have e : (fun x => patch s h x + δ * (patch s h x)^2) =
      s.indicator (fun _ => h + δ * h^2) := by
    ext x
    by_cases hx : x ∈ s <;> simp [patch, hx]
  rw [e, integral_indicator hs, setIntegral_const, smul_eq_mul]

lemma cap_with_rear {s : Cut} (hs : MeasurableSet s) (hp : Reg p)
    (hpos : ∀ᵐ x ∂ω, 0 ≤ p x) {h} (hh : ∀ᵐ x ∂ω, p x ≤ h) (δ : ℝ) :
    cap δ (B.shade A (p ⊔ patch sᶜ h)) - cap δ (B.screen A sᶜ h) =
      Real.log (Nat.card A) * ∫ x in s, (p x + δ * (p x)^2) ∂ω := by
  have hq := reg_patch hs.compl h
  have hr := hp.sup hq
  rw [screen, cap_shade B A hr, cap_shade B A hq, ← mul_sub,
    ← integral_sub (integrable_cost hr δ) (integrable_cost hq δ), ← integral_indicator hs]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpos, hh] with x hx hy
  by_cases xs : x ∈ s
  · simp [patch, xs, hx]
  · simp [patch, xs, hy]

end Bank

/-- Angular join rule in finite registers. -/
class ShadeJoinAPI (B : Bank) : Prop where
  sees_sup {A : AL} {X : L} {x : State B.geo X} {f : X → A}
    {p q} (hp : Reg p) (hq : Reg q)
    (h : Sees (B.shade A p) x f) (k : Sees (B.shade A q) x f) :
    Sees (B.shade A (p ⊔ q)) x f

lemma ShadeJoinAPI.least {B : Bank} [ShadeJoinAPI B] {A : AL} {p q}
    (hp : Reg p) (hq : Reg q) {w : Em B.geo A}
    (h : B.shade A p ≤ w) (k : B.shade A q ≤ w) :
    B.shade A (p ⊔ q) ≤ w :=
  ShadeJoinAPI.sees_sup (f := id) (x := w.state) hp hq h k

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
