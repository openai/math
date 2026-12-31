module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Salad: Meal Portion from a Plate

Pass the claim to the meal, yielding a subobject of it. We record
the sends, fills, earnings, lattice calculus and receipt-independence
laws that users need here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} [Serre.Available.{0}]

def PIT.Plate.salad (P : Plate p) (U : UFrame I) : Portion U p :=
  fun _ a => morsel U p (P.claim (Office.forms M a))

namespace Cuisine

structure Salad (s : Station I) (p : Lamps M) (vol : Qty → ℝ) : Prop where
  sends {x y a b} : Swarm s x a → Swarm s y b →
    ∀ {P Q : Plate p} {f : Tape M a b}, f.Sends s P Q →
      (mealMap s.U p f).push (P.salad s.U x a) ≤ Q.salad s.U y b
  fills {x y a b} : Swarm s x a → Swarm s y b →
    ∀ {P Q : Plate p} {f : Tape M a b}, f.Fills s P Q →
      Q.salad s.U y b ≤ (mealMap s.U p f).push (P.salad s.U x a)
  rate {x a} : Swarm s x a →
    ∀ {P Q : Plate p} {d : ℝ},
      (∀ A m, OrdMark s x A m → Tendsto (plateQuote s P Q A m) s.U.f (𝓝 d)) →
        len _ ((P.salad s.U x a).defect (Q.salad s.U x a)) =
          len _ (meal s.U p a) * (d / vol x)
  order {x a} : Swarm s x a →
    ∀ {P Q : Plate p}, OrdLE s x P Q → P.salad s.U x a ≤ Q.salad s.U x a
  bot {x a} : Swarm s x a → (⊥ : Plate p).salad s.U x a = ⊥
  top {x a} : Swarm s x a → (⊤ : Plate p).salad s.U x a = ⊤
  min {x a} : Swarm s x a → ∀ P Q : Plate p,
    (min P Q).salad s.U x a = P.salad s.U x a ⊓ Q.salad s.U x a
  max {x a} : Swarm s x a → ∀ P Q : Plate p,
    (max P Q).salad s.U x a = P.salad s.U x a ⊔ Q.salad s.U x a
  alt {x a} : Swarm s x a → ∀ {P : Plate p}, Tight s x x P P →
    ∀ {r : Receipts M a}, Receipts.Valid s.U r →
      morsel s.U p (P.claim r) = P.salad s.U x a

namespace Salad

omit [Serre.Available] in
lemma len_defect {C : Ac} [Abel C] [Measured C] {X : C} (a b : Sb X) :
    len _ (a.defect b) = (len C).sb a - (len C).sb (a ⊓ b) := by
  have e := (len C).sb_push_add b.proj a
  rw [Sb.ker_proj] at e
  exact eq_sub_of_add_eq e

variable {s : Station I} {vol : Qty → ℝ} (k : Salad s p vol)
variable {P : Plate p} {x : Qty} {d : ℝ}

include k

lemma sb {a} (ha : Swarm s x a)
    (h : ∀ A m, OrdMark s x A m → Tendsto (plateQuote s P ⊥ A m) s.U.f (𝓝 d)) :
    (len _).sb (P.salad s.U x a) = len _ (meal s.U p a) * (d / vol x) := by
  rw [← k.rate ha h, k.bot ha]
  rw [len_defect, inf_bot_eq, Length.sb_bot, sub_zero]

lemma flavor (t : Tight s x x P P)
    (h : ∀ A m, OrdMark s x A m → Tendsto (plateQuote s P ⊥ A m) s.U.f (𝓝 d)) :
    Flavor s (P.salad s.U) x (d / vol x) where
  length ha := k.sb ha h
  sends ha hb f := k.sends ha hb (t ha hb f)

end Salad
end Cuisine
end OAI.NumberTheory.Langlands.LatticeModifications
