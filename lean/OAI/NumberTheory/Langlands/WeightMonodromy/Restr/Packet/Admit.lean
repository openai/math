module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Order admission

Pointwise anchor bound for calibrating a profile generically at a packet
width D. This condition by itself does not include a folding cost.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

variable {K P : GField}

def Admit (r : Request K P) (D : ℝ) (x : StepProfile K.G) : Prop :=
  ∀ b g, x b g * logPrime r.anchor ≤ D

namespace Admit

variable {r : Request K P} {D : ℝ} {x y : StepProfile K.G}

private theorem nonneg (r : Request K P) : 0 ≤ logPrime r.anchor :=
  Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le)

theorem zero (r : Request K P) (h : 0 ≤ D) : Admit r D 0 :=
  fun _ _ => by simpa using h

theorem mono (hx : Admit r D x) (hy : y ≤ x) : Admit r D y :=
  fun b g => (mul_le_mul_of_nonneg_right (hy b g) (nonneg r)).trans (hx b g)

theorem sup (hx : Admit r D x) (hy : Admit r D y) : Admit r D (x ⊔ y) := by
  intro b g
  change max (x b g) (y b g) * _ ≤ D
  rcases max_choice (x b g) (y b g) with h|h
  · rw [h]
    exact hx b g
  · rw [h]
    exact hy b g

theorem scale (hx : Admit r D x) {t : ℝ} (ht : t ≤ 1) : Admit r D (x.scale t) :=
  hx.mono (fun b g => mul_le_of_le_one_left (x.nonneg b g) (max_le ht zero_le_one))

end Admit

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
