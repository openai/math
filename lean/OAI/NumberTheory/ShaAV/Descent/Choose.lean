module

public import OAI.NumberTheory.ShaAV.Twist.Basic
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Covariant choice of local centers

If a twisted action admits points defined over each p-adic field,
one can choose the centers compatibly. Pick orbit representatives
for the embedded copies of ℚ_p.
-/

public section

set_option autoImplicit false

namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {F : Amb} {X : Type*} {p : Nat.Primes}

/-- Choose centers and transport. -/
lemma choose_ctr (A : Action F X) (h : ∀ e : Pad p, ∃ x, A.Defined (padQ e) x) :
    ∃ c : Pad p → X,
      (∀ (e e' : Pad p) (g : fixer F), (∀ z, ‖e' (g.val z)‖ = ‖e z‖) → A.act g (c e) = c e') ∧
      ∀ e, A.Defined (padQ e) (c e) := by
  choose x hx using h
  let r : Setoid (Pad p) :=
    { r := fun e e' => ∃ g : fixer F, ∀ y, g.val (padMap e y) = padMap e' y
      iseqv := {
        refl := fun _ => ⟨1, fun _ => rfl⟩
        symm := by
          rintro e e' ⟨g, hg⟩
          exact ⟨g⁻¹, fun y => by rw [← hg]; exact g.val.symm_apply_apply _⟩
        trans := by
          rintro _ _ _ ⟨g, hg⟩ ⟨k, hk⟩
          exact ⟨k * g, fun y => (congrArg k.val (hg y)).trans (hk y)⟩
      } }
  let rep (e) := (Quotient.mk r e).out
  have hr (e) : ∃ g : fixer F, ∀ y, g.val (padMap (rep e) y) = padMap e y :=
    Quotient.exact (Quotient.out_eq (Quotient.mk r e))
  choose f hf using hr
  let c (e) := A.act (f e) (x (rep e))
  have hcov (e e') (g : fixer F) (hg : ∀ y, g.val (padMap e y) = padMap e' y) :
      A.act g (c e) = c e' := by
    have hq : Quotient.mk r e = Quotient.mk r e' := Quotient.sound ⟨g, hg⟩
    have he : rep e = rep e' := congrArg Quotient.out hq
    unfold c
    rw [← Action.act_mul, ← he]
    apply (hx _).act_congr
    rintro _ ⟨y, rfl⟩
    change g.val ((f e).val (padMap (rep e) y)) = (f e').val (padMap (rep e) y)
    rw [hf, hg, he, hf]
  refine ⟨c, ?_, fun e g hg => hcov e e g (fixes_padQ.mp hg)⟩
  intro e e' g hg
  refine hcov e e' g fun y => ?_
  -- As in `ShaFiniteness`, the norm records the embedded ℚ_p.
  rw [← padMap_eq (e := g.val.trans e') hg]
  exact g.val.apply_symm_apply _

end SAV.Descent
