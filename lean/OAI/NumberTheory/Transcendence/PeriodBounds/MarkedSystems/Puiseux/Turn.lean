module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Inertia
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-!
# The standard generator of Puiseux inertia
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries Series Inertia

private def phase {k : Type*} [Field k] (σ : qbar →+* k) (e : ℕ+) : kˣ :=
  Units.mk0 _ ((map_ne_zero σ).mpr (tateRoot_ne_zero e))

private lemma coherent_phase {k : Type*} [Field k] (σ : qbar →+* k) : Coherent (phase σ) where
  one := Units.ext (show σ (tateRoot 1) = 1 from (congrArg σ
    (by simpa using tateRoot_pow 1 : tateRoot 1 = 1)).trans (map_one σ))
  compat e d := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change σ (tateRoot ((e : ℕ) * d)) ^ (d : ℕ) = σ (tateRoot e)
    rw [← map_pow]
    refine congrArg σ ?_
    simpa [Nat.mul_div_cancel_left _ e.pos] using
      tateRoot_pow_div (dvd_mul_right (e : ℕ) (d : ℕ))

private lemma generator_phase {k : Type*} [Field k] (σ : qbar →+* k)
    (τ : Inertia k) (h : ∀ e, τ.Acts e (phase σ e)) : Generator τ :=
  fun e => ⟨_, h e, (isPrimitiveRoot_tateRoot e).map_of_injective σ.injective⟩

public section

lemma exists_generator (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ σ : Inertia k, Generator σ := by
  let f : qbar →+* k := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨σ,h,-⟩ := (coherent_phase f).exists_inertia
  exact ⟨σ, generator_phase f σ h⟩

def wheelRoot (e : ℕ+) : ℂˣ := phase qbar.val.toRingHom e

lemma coe_wheelRoot (e : ℕ+) : (wheelRoot e : ℂ) = q (1 / (e : ℕ)) := by
  rw [q, ← mul_div_assoc, mul_one]; exact coe_tateRoot e

/-- Standard generator. -/
def wheel : Inertia ℂ :=
  (coherent_phase qbar.val.toRingHom).exists_inertia.choose

lemma acts_wheel (e : ℕ+) : Acts wheel e (wheelRoot e) :=
  (coherent_phase qbar.val.toRingHom).exists_inertia.choose_spec.1 e

lemma generator_wheel : Generator wheel :=
  generator_phase qbar.val.toRingHom wheel acts_wheel

lemma wheel_send (e : ℕ+) (x : ℂ⸨X⸩) :
    wheel (send e x) = send e (rescale (wheelRoot e) x) :=
  generator_wheel.rescale (acts_wheel e) x

lemma wheel_pow_send (e : ℕ+) (n : ℕ) (x : ℂ⸨X⸩) :
    (wheel ^ n) (send e x) = send e (rescale (wheelRoot e ^ n) x) :=
  generator_wheel.rescale ((acts_wheel e).pow n) x

end
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
