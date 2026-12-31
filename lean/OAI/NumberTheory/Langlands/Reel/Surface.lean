module

public import OAI.NumberTheory.Langlands.ReelRoll
public import OAI.NumberTheory.Langlands.BlochKato.Surface

/-!
# The surfaces through a reel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (S : Roll K) (k : ℕ)

/-- The base surface (no primes opened) at width k. Corners can be taken as usual. -/
def surface : _root_.OAI.NumberTheory.Langlands.BlochKato.Surface (C.G k) where
  score := C.score S k
  majorize i f ε hε := by
    cases i
    · obtain ⟨g, a, b, c, -⟩ := (C.score_valid S k).majorant_H f ε hε
      exact ⟨g, b, a, c⟩
    · obtain ⟨g, a, b, c, -⟩ := (C.score_valid S k).majorant_V f ε hε
      exact ⟨g, b, a, c⟩
  good := C.good
  phi := C.phi k
  opened := ∅

theorem surface_score : (C.surface S k).score = C.score S k := rfl
theorem surface_good : (C.surface S k).good = C.good := rfl
theorem surface_phi : (C.surface S k).phi = C.phi k := rfl
theorem surface_opened : (C.surface S k).opened = ∅ := rfl

end OAI.NumberTheory.Langlands.Reel
