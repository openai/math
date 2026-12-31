module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker

/-!
# Sticker slots at an Era
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter
open scoped Ac

open scoped Topology

variable {I : Type} {M : Machine I}

/-- A sticker with fixed exact widths, and limiting weight. -/
structure Slot (s : PIT.Station I) (A : I → Tokens) (m : I → Marker) (x : Qty)
    (E : Battery M) (c : ℝ) : Prop where
  lit : Stereo.Sticker.Lit ⟨A,m,x⟩ s
  fare : ∀ᶠ i in s.U.f, (A i).width = x
  tends : Tendsto (fun i => (M.bench i).rank (E i) * s.unit m i) s.U.f (𝓝 c)

lemma Slot.repad {s} {A : I → Tokens} {m x} {E : Battery M} {c}
    (h : Slot s A m x E c) {p} (pad : 0 ≤ p) (start : I → Tokens → Prop) :
    Slot { s with pad := p, starts := start } A m x E c := by
  have k := h.lit
  have near : Near { s with pad := p, starts := start } (fun i => (A i).width) x := {
    k.width with
    upper := fun _ _ hε => h.fare.mono fun _ eq => eq ▸
      le_trans (le_add_of_nonneg_right pad) (le_add_of_nonneg_right hε.le)
  }
  exact ⟨{ k with width := near }, h.fare, h.tends⟩
