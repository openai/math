module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Peeler
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Peeling to the left

`Portion.peel` turns an assignment of subobjects of meals on unilateral packets
(e.g. a salary cut) into one on joint packets. It goes via blur to the left and
restores the evaluation via the unblur isomorphism.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {M : Machine I}

abbrev Portion (U : UFrame I) (p : Lamps M) :=
  Qty → (a : Batch M.N) → Sb (meal U p a)

variable {U : UFrame I} {p : Lamps M}

def Portion.peel (r : Portion U p) (S : Finset ℕ) : Portion U p :=
  fun x a => (mealMap U p (M.unblur S a)).push (r (x.onSlots S) (M.blur S a))

namespace Peeler

variable {s : Station I} {S T : Finset ℕ} {x y : Qty} {a b : Batch M.N}
    (k : Peeler s p S T)

include k

lemma mealIso (ha : Tandem s p S T x a) :
    (mealMap s.U p (M.unblur S a)).IsIso :=
  mealMap_isIso_of_annual (k.iso ha)

lemma lensLen (ha : Tandem s p S T x a) :
    len _ (meal s.U p (M.blur S a)) = len _ (meal s.U p a) :=
  (len _).isIso (k.mealIso ha)

lemma lensLift (ha : Tandem s p S T x a)
    (hb : Swarm (s.onSlots S) y b) (f : Tape M b a) :
    ∃ g : Tape M b (M.blur S a),
      mealMap s.U p g ≫ₐ mealMap s.U p (M.unblur S a) = mealMap s.U p f := by
  obtain ⟨g, e⟩ := k.lift ha hb.toShoal f
  obtain ⟨_, c⟩ := k.cal
  refine ⟨g, (mealMap_seq _ _ ?_).symm.trans (mealMap_congr p e)⟩
  exact c.hasRoom (k.swarm ha)

lemma lensSquare (ha : Tandem s p S T x a) (hb : Tandem s p S T y b) (f : Tape M a b) :
    ∃ g : Tape M (M.blur S a) (M.blur S b),
      mealMap s.U p g ≫ₐ mealMap s.U p (M.unblur S b) =
        mealMap s.U p (M.unblur S a) ≫ₐ mealMap s.U p f := by
  obtain ⟨g, e⟩ := k.lensLift hb (k.swarm ha) ((M.unblur S a).seq f)
  exact ⟨g, e.trans (mealMap_seq _ _ ha.holds)⟩

variable {r t : Portion s.U p}

lemma peelLength (ha : Tandem s p S T x a) (r : Portion s.U p) :
    (len _).sb (r.peel S x a) = (len _).sb (r (x.onSlots S) (M.blur S a)) :=
  (len _).sb_push_monic (k.mealIso ha).monic _

/-- Given *any* peel via an incoming tape whose meal map is an iso, we can
compare its charge to that of the canonical peel by transporting unilaterally.
Here `y` may be unrelated provided the transport hypothesis holds. -/
lemma peelVia (ha : Tandem s p S T x a)
    (hb : Swarm (s.onSlots S) y b) (f : Tape M b a) (iso : (mealMap s.U p f).IsIso)
    (v : Sb (meal s.U p b))
    (h : ∀ g : Tape M b (M.blur S a), (mealMap s.U p g).IsIso →
      (mealMap s.U p g).push v = r (x.onSlots S) (M.blur S a)) :
    (mealMap s.U p f).push v = r.peel S x a := by
  obtain ⟨g, e⟩ := k.lensLift ha hb f
  rw [← e] at iso ⊢
  rw [Mor.seq_push, h g (iso.of_seq_left (k.mealIso ha))]
  rfl

lemma peelIso (ha : Tandem s p S T x a) (hb : Tandem s p S T y b)
    (h : ∀ g : Tape M (M.blur S a) (M.blur S b),
      (mealMap s.U p g).IsIso →
      (mealMap s.U p g).push (r (x.onSlots S) (M.blur S a)) =
        t (y.onSlots S) (M.blur S b))
    (f : Tape M a b) (iso : (mealMap s.U p f).IsIso) :
    (mealMap s.U p f).push (r.peel S x a) = t.peel S y b := by
  obtain ⟨g, e⟩ := k.lensSquare ha hb f
  have hi := (k.mealIso ha).seq iso
  rw [← e] at hi
  unfold Portion.peel
  rw [← Mor.seq_push, ← e, Mor.seq_push, h g (hi.of_seq_left (k.mealIso hb))]

lemma peelSends (ha : Tandem s p S T x a) (hb : Tandem s p S T y b)
    (h : ∀ g : Tape M (M.blur S a) (M.blur S b),
      (mealMap s.U p g).push (r (x.onSlots S) (M.blur S a)) ≤
        t (y.onSlots S) (M.blur S b))
    (f : Tape M a b) :
    (mealMap s.U p f).push (r.peel S x a) ≤ t.peel S y b := by
  obtain ⟨g, e⟩ := k.lensSquare ha hb f
  unfold Portion.peel
  rw [← Mor.seq_push, ← e, Mor.seq_push]
  exact Mor.push_mono _ (h g)

end Peeler
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
