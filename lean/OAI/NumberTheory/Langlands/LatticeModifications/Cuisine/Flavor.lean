module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Portion
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Reliable fixed-width portion and peel interpretation. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {M : Machine I}
  {p : Lamps M}

structure Flavor (s : Station I) (r : Portion s.U p) (x : Qty) (c : ℝ) : Prop where
  length {a} : Swarm s x a →
    (len _).sb (r x a) = len _ (meal s.U p a) * c
  sends {a b} : Swarm s x a → Swarm s x b →
    ∀ f : Tape M a b, (mealMap s.U p f).push (r x a) ≤ r x b

variable {a b : Batch M.N}
variable {s : Station I} {r : Portion s.U p} {x : Qty} {c : ℝ}

lemma Flavor.iso (h : Flavor s r x c) (ha : Swarm s x a) (hb : Swarm s x b)
    (f : Tape M a b) (i : (mealMap s.U p f).IsIso) :
    (mealMap s.U p f).push (r x a) = r x b := by
  refine Measured.faithful.sb_eq (h.sends ha hb f) ?_
  change (len _).sb _ = (len _).sb _
  rw [(len _).sb_push_monic i.monic, h.length ha, h.length hb, (len _).isIso i]

namespace Peeler
variable {S T : Finset ℕ} (k : Peeler s p S T)
include k

lemma peel_length (h : Flavor (s.onSlots S) r (x.onSlots S) c)
    (hb : Tandem s p S T x b) :
    (len _).sb (r.peel S x b) = len _ (meal s.U p b) * c := by
  rw [k.peelLength hb, ← k.lensLen hb]
  exact h.length (k.swarm hb)

lemma peel_via (h : Flavor (s.onSlots S) r (x.onSlots S) c)
    (ha : Swarm (s.onSlots S) (x.onSlots S) a) (hb : Tandem s p S T x b)
    (f : Tape M a b) (i : (mealMap s.U p f).IsIso) :
    (mealMap s.U p f).push (r (x.onSlots S) a) = r.peel S x b :=
  k.peelVia hb ha f i _ (h.iso ha (k.swarm hb))

lemma peel_in (h : Flavor (s.onSlots S) r (x.onSlots S) c)
    (ha : Swarm (s.onSlots S) (x.onSlots S) a) (hb : Tandem s p S T x b)
    (f : Tape M a b) :
    (mealMap s.U p f).push (r (x.onSlots S) a) ≤ r.peel S x b := by
  obtain ⟨g, e⟩ := k.lensLift hb ha f
  rw [← e, Mor.seq_push]
  exact Mor.push_mono _ (h.sends ha (k.swarm hb) g)
end Peeler
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
