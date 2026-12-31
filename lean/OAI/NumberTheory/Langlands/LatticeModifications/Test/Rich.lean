module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Pencil

/-!
# Availability of testers with flexible pencils
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab


variable {ι : Type}

/-- A good tester with pencils in any finite list of interior rational directions. -/
structure Rich (S : Test ι) (d : ℕ) : Prop extends S.Good where
  finite : Finite ι
  pencil {σ : Type} [Fintype σ] (s : Stencil σ ι)
    (hs : ∀ i, S.cone.Pos (qr (s.dir i))) :
    ∃ g : σ → ℕ, (∀ i, g i ≤ d) ∧ Nonempty (S.Pencil g s)

theorem Rich.mono {S : Test ι} {d e : ℕ} (h : S.Rich d) (le : d ≤ e) : S.Rich e :=
  ⟨h.toGood, h.finite, fun s hs => by
    obtain ⟨g,b,p⟩ := h.pencil s hs
    exact ⟨g, fun i => (b i).trans le, p⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test
