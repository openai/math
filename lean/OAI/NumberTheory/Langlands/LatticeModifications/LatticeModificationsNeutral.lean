module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Neutrality of a profile

Paper 4. For any number of factors, compare charge sums
against all invariant functions; equivalently test one orbit at a time.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} (σ : Equiv.Perm E)

/-- Total charge weighted by a coefficient on each factor. -/
def Step.chargeSum (w : List (Step n E)) (a : E → ℤ) : ℤ :=
  (w.map fun s => a s.factor * s.charge).sum

namespace Step

lemma chargeSum_append (w v : List (Step n E)) (a : E → ℤ) :
    chargeSum (w ++ v) a = chargeSum w a + chargeSum v a := by
  simp [chargeSum]

lemma chargeSum_map (w : List (Step n E)) {E' : Type} (f : E → E') (a : E' → ℤ) :
    chargeSum (w.map (·.map f)) a = chargeSum w (a ∘ f) := by
  simp only [chargeSum, List.map_map, Function.comp_def, map_factor, map_charge]

lemma chargeSum_perm {w v : List (Step n E)} (h : w.Perm v) (a : E → ℤ) :
    chargeSum w a = chargeSum v a :=
  (h.map _).sum_eq

end Step


open Step in
/-- Zero charge against any invariant function. -/
def Neutral (w : List (Step n E)) : Prop :=
  ∀ a : E → ℤ, (∀ e, a (σ e) = a e) → chargeSum w a = 0

namespace Neutral

open Step

lemma nil : Neutral (n := n) σ [] := fun _ _ => rfl

variable {σ} {w v : List (Step n E)}

lemma append (hw : Neutral σ w) (hv : Neutral σ v) : Neutral σ (w ++ v) :=
  fun a ha => by rw [chargeSum_append, hw a ha, hv a ha, add_zero]

lemma perm (h : Neutral σ w) (e : w.Perm v) : Neutral σ v :=
  fun a ha => (chargeSum_perm e.symm a).trans (h a ha)

lemma map (h : Neutral σ w) {E' : Type} (f : E → E') {σ' : Equiv.Perm E'}
    (hf : ∀ e, f (σ e) = σ' (f e)) : Neutral σ' (w.map (·.map f)) :=
  fun a ha => (chargeSum_map ..).trans (h _ fun e => by simp only [Function.comp, hf, ha])

lemma rotate_iff :
    Neutral σ (v.map (·.map σ) ++ w) ↔ Neutral σ (w ++ v) := by
  unfold Neutral
  apply forall_congr' fun a => forall_congr' fun ha => ?_
  rw [chargeSum_append, chargeSum_append, chargeSum_map,
    show a ∘ σ = a from funext ha, add_comm]

lemma rotate (h : Neutral σ (w ++ v)) : Neutral σ (v.map (·.map σ) ++ w) :=
  rotate_iff.mpr h

end Neutral

end OAI.NumberTheory.Langlands.LatticeModifications
