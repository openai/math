module

public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Change of sites, fields, normalization
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

namespace Price

variable {X Y K L α : Type} [Field K] [Field L]

/-- Pull back the site assignment. -/
def along (p : Price X K) (f : Y → X) : Price Y K :=
  Test.lift (fun A t => p.eval (A.map f) t) <| by
    intro _ _ _ _ _ _ _ _ g h
    exact p.eval_pad g (fun x a b => by simp only [Format.map_eqAt, h.fmt]) h.coeff h.zero

@[simp]
theorem along_eval (p : Price X K) (f : Y → X) [Finite α] (A : Format Y α) (t : α → K) :
    (p.along f).eval A t = p.eval (A.map f) t := by
  simp only [along, eval, Test.lift_mk]

/-- Pull back along a field extension. -/
def over (p : Price X L) (f : K →+* L) : Price X K :=
  Test.lift (fun A t => p.eval A (f ∘ t)) <| by
    intro _ _ _ _ _ _ _ _ g h
    exact p.eval_pad g h.fmt (fun _ => congrArg f (h.coeff _))
      (fun b hb => by rw [Function.comp_apply, h.zero b hb, map_zero])

@[simp]
theorem over_eval (p : Price X L) (f : K →+* L) [Finite α] (A : Format X α) (t : α → K) :
    (p.over f).eval A t = p.eval A (f ∘ t) := by
  simp only [over, eval, Test.lift_mk]

/-- Scale all prices by the same constant. -/
def scale (p : Price X K) (r : ℝ) : Price X K :=
  fun x => ↑r * p x

@[simp]
theorem scale_eval (p : Price X K) (r : ℝ) [Finite α] (A : Format X α) (t : α → K) :
    (p.scale r).eval A t = ↑r * p.eval A t := rfl

variable [SMul ℝ X]

/-- Price after simultaneous spatial and price-scale change as in
P1 Theorem 28 (adelic). For use with positive `r`. -/
def rescale (p : Price X K) (r : ℝ) : Price X K :=
  (p.along (r⁻¹ • ·)).scale r

@[simp]
theorem rescale_eval (p : Price X K) (r : ℝ) [Finite α] (A : Format X α) (t : α → K) :
    (p.rescale r).eval A t = ↑r * p.eval (A.map (r⁻¹ • ·)) t := by
  rw [rescale, scale_eval, along_eval]

/-- Homogeneous of degree one in placement dilations. -/
def Homogeneous (p : Price X K) : Prop :=
  ∀ r : ℝ, 0 < r → p.along (r • ·) = p.scale r

end Price

namespace Tariff

variable {K : Type} [Field K]

/-- Multiply the scale by `r`. -/
def times (τ : Tariff K) (r : ℝ) (hr : 0 < r) : Tariff K :=
  match τ with
  | .finite v hv c hc => .finite v hv (r * c) (mul_pos hr hc)
  | .infinite σ c hc => .infinite σ (r * c) (mul_pos hr hc)

end Tariff
end OAI.NumberTheory.Langlands.Tensor
