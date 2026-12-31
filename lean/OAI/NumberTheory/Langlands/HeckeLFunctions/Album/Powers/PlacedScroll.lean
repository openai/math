module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Chern
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Horizontal
public import OAI.NumberTheory.Langlands.Hyper.ExtOne.OneMono

/-!
# Chern class of line, in the cohomology ring
-/

public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands

open Harmonic FundamentalCurve Sites Forms Hyper CompactlySupported

variable {k : Type} [Field k] [Points k] [HaveOmega k]
  {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P : Permission G.Z} {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ}

/-- Placed dlog Chern class equals c₁ in the cohomology ring. -/
lemma Powers.place_scroll (p : A.Powers d₀) (w : (A.U P).Written)
    (N : Cutoff) (h : P.Dvs G.Pt) :
    RingH.ofH (ExtOne.into (A.score N P).entry
      (ExtOne.complex (A := (A.trial P).A) (atScalars _)
        (w.scroll true h).chern)) =
    H.c₁ (T := A.trial P) N (p.sound P).good (Complexif.incl h) := by
  have e : H.chLabel G.Pt P (Complexif.incl h) =
      Complexif.incl (E := H.Labels G.Pt P) (0,-h) := by
    apply Complexif.ext
    · exact Prod.ext neg_zero rfl
    · exact neg_zero
  erw [c₁_apply, Palette.mark_apply, e, ← Trial.Good.boundary_complex]
  rw [w.scroll_reduced h (p.sound P).good (p.sound P).abundant]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
