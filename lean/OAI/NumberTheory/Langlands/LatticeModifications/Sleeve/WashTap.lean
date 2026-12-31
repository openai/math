module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Wash.Clamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.WashInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Interlock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
import Mathlib.Tactic.Linarith

/-!
# Wrapping vertical observations using unary interlock
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]

open Keel
variable {s : Station I} {p q : Lamps M} {a b : Batch M.N}

lemma ink_post {f : Tape M a b} {P Q : Plate p}
    (va : Receipts.Valid s.U (Office.forms M a))
    (vb : Receipts.Valid s.U (Office.forms M b))
    (k : f.Sends s P Q ∧ f.Fills s P Q) :
    (wireMap s.U p f).push (ink s.U a P) = ink s.U b Q :=
  le_antisymm ((f.sends_iff_air ..).mp k.1 _ _ va vb)
    ((f.fills_iff_air ..).mp k.2 _ _ va vb)

section
variable {x : Qty} (k : Reckoning s p x (Office.forms M a))

include k

lemma ink_le {P Q : Plate p} (h : OrdLE s x P Q) :
    ink s.U a P ≤ ink s.U a Q := (subtle_iff_air ..).mp (k.order h)

lemma ink_fork {P Q R : Plate p} (h : OrdLE s x P (Q ⊔ R)) :
    ink s.U a P ≤ ink s.U a Q ⊔ ink s.U a R := by
  apply (ink_le k h).trans
  have z := (subtle_iff_air ..).mp (k.max Q R).1
  rw [Fuse.cut_sup] at z
  exact z

end

namespace Wash
variable [ShadeTools]

lemma tapped {w : Wash s.U p q} (f : Tape M a b)
    (ga : (plank s.U q).ok (glow q a))
    (gb : (plank s.U q).ok (glow q b))
    {x : Qty} (k : Reckoning s p x (Office.forms M a))
    {V K : ℚ → Bool → Plate p} {live : ℚ → Prop} {e : ℚ}
    (lock : Interlock s V K x live e) {z d : ℚ} (zn : 0 ≤ z) (dp : 0 < d) (ed : e ≤ d)
    (entry : ∀ u, Room d z u → live u)
    {v : ℚ → Vault p}
    (bind : ∀ u, Room d z u → ∀ c,
      (wireMap s.U p f).push (ink s.U a (V u c)) = (v u).cut s.U b c)
    {Q : ℚ → Plate q}
    (matchesInk : ∀ u, Shades.Matches w.S s (K u false) (Q u))
    {T : ℚ → Sb (meal s.U q b)}
    (inkT : ∀ u, Room d z u →
      T u = (mealMap s.U q f).push ((Q u).salad s.U x a))
    {ε : ℝ} (cost : (len _).sb (T z) ≤ (len _).sb (T (z+d)) + ε) :
    w.Wraps gb v z d (fun u => (wireMap s.U p f).push (ink s.U a (K u false))) T ε where
  prints u r := by
    rw [inkT u r]
    exact (prints_salad ga (matchesInk u) x).post gb f
  keeps u r := by
    rw [← bind u r, ← bind 0 ⟨le_rfl,r.1.trans r.2⟩, ← Mor.push_sup]
    exact Mor.push_mono _ (ink_fork k (lock.keep (entry u r)))
  enters := by
    have plus : Room d z (z+d) := ⟨by linarith, by linarith⟩
    rw [← bind _ plus]
    exact Mor.push_mono _ (ink_le k (lock.enter
      (entry z ⟨zn,by linarith⟩) (entry _ plus) (by linarith)))
  cost := cost
