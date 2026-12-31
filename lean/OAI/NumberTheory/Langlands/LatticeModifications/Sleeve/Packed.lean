module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Word

/-!
# Packing a stride through an exact box of sticker slots
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Cuisine

variable {I : Type} {M : Machine I}
    {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M}

/-- A stride cube through exact sticker slots.
The battery is E⊗P; assume diamond as well. -/
structure Packed (s : PIT.Station I) (f : ∀ j, StepOp (Y j) P)
    (A : Vtx n → I → Tokens) (m : I → Marker) (x : Vtx n → Qty)
    (E : Battery M) (c : ℝ) : Prop where
  slot (v) : Slot (M := M) s (A v) m (x v) (fun i => E i ⊗ₒ P i) c
  paves : ∀ᶠ i in s.U.f, Paves (fun j => Y j i) (fun v => A v i)
  diamond : ∀ᶠ i in s.U.f, (strideBox f A E).Diamond i

lemma Packed.repad {s} {f : ∀ j, StepOp (Y j) P} {A m x E c}
    (h : Packed s f A m x E c) {p} (pad : 0 ≤ p) (start : I → Tokens → Prop) :
    Packed { s with pad := p, starts := start } f A m x E c :=
  ⟨fun v => (h.slot v).repad pad start, h.paves, h.diamond⟩
