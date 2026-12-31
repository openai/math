module

public import Mathlib.Basic.Logic.Basic

/-!
# Synchronization

Index-respecting heterogeneous equality, for convenience in transporting
e.g. a whole panel operation along a wire identification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

universe u v w u'

inductive Sync {ι : Sort u} (P : ι → Sort v) {i : ι} (x : P i) :
    {j : ι} → P j → Prop where
  | refl : Sync P x x

namespace Sync

variable {ι : Sort u} {κ : Sort u'} {P : ι → Sort v} {Q : κ → Sort w}
  {i j k : ι} {x : P i} {y : P j} {z : P k}

@[symm]
lemma symm (h : Sync P x y) : Sync P y x := by
  cases h; exact .refl

lemma trans (h : Sync P x y) (e : Sync P y z) : Sync P x z := by
  cases h; exact e

lemma src (h : Sync P x y) : i = j := by
  cases h; rfl

lemma heq (h : Sync P x y) : HEq x y := by
  cases h; exact .refl _

lemma eq {y : P i} (h : Sync P x y) : x = y :=
  eq_of_heq h.heq

lemma of_eq {y : P i} (e : x = y) : Sync P x y := by
  subst y; exact .refl

lemma of_heq (e : i = j) (s : HEq x y) : Sync P x y := by
  subst j; exact of_eq (eq_of_heq s)

lemma transport (e : i = j) : Sync P x (Eq.rec (motive := fun j _ => P j) x e) := by
  subst j; exact .refl

lemma map (φ : ι → κ) (f : (i : ι) → P i → Q (φ i)) (h : Sync P x y) :
    Sync Q (f i x) (f j y) := by
  cases h; exact .refl

lemma via {φ : ι → κ} {x : Q (φ i)} {y : Q (φ j)}
    (h : Sync (fun i => Q (φ i)) x y) : Sync Q x y :=
  of_heq (congrArg φ h.src) h.heq

lemma pre {φ : ι → κ} {x : Q (φ i)} {y : Q (φ j)}
    (h : Sync Q x y) (e : i = j) : Sync (fun i => Q (φ i)) x y :=
  of_heq e h.heq


end Sync

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
