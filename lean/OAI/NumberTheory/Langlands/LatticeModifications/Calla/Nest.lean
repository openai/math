module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical

/-!
# Ordinary year words with independently nested zoom scales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply Filter

variable {I : Type} {U : UFrame I}

/-- The second zoom is faster than *any* function of the first. -/
def Later (U : UFrame I) (s t : I → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∀ᶠ i in U.f, f (s i) < t i

def Compare (U : UFrame I) (s t : I → ℕ) : Prop :=
  s = t ∨ Later U s t ∨ Later U t s

/--
Slow palette regime:
each badge is an actual request; zooms are lane-wise. Each participating lane
zooms to infinity; zooms are either identical or iteratively separated.
-/
structure Nest (U : UFrame I) (w : Badges) (z : I → Badge → ℕ) : Prop where
  requests (b) : b ∈ w → ∃ r : Request, b = r.badge
  lane {a b : Badge} : a.lane = b.lane → ∀ i, z i a = z i b
  big (b) : b ∈ w → Tendsto (fun i => z i b) U.f atTop
  sep (a) : a ∈ w → ∀ b ∈ w, Compare U (fun i => z i a) (fun i => z i b)

def Core (w : Badges) : Prop :=
  ∀ b ∈ w, ∃ t m n c q, b = (Request.core t m n c q).badge

namespace Nest

variable {w : Badges} {z : I → Badge → ℕ} (h : Nest U w z)

include h

lemma mild (b) (hb : b ∈ w) : b.exp < 1 := by
  obtain ⟨r,rfl⟩ := h.requests b hb
  exact r.expo.2.2

/-- Extends unchanged on used lanes. -/
lemma adjust {w' : Badges}
    (lanes : ∀ b ∈ w', ∃ c ∈ w, b.lane = c.lane)
    (req : ∀ b ∈ w', ∃ r : Request, b = r.badge) :
    Nest U w' z where
  requests := req
  lane := h.lane
  big b hb := by
    obtain ⟨c,hc,e⟩ := lanes b hb
    simp only [h.lane e]
    exact h.big c hc
  sep a ha b hb := by
    obtain ⟨c,hc,e⟩ := lanes a ha
    obtain ⟨d,hd,e'⟩ := lanes b hb
    simp only [h.lane e,h.lane e']
    exact h.sep c hc d hd

end Nest
end OAI.NumberTheory.Langlands.LatticeModifications.Calla
