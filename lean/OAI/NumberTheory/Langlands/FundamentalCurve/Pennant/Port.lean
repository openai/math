module

public import OAI.NumberTheory.Langlands.Pennant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-!
# Ports (maps with spectator)

Used to carry extra structure through renewal. A port is like a map of pennants,
but allowing a tensor factor (in applications a neutral, so the tape component
at a good width is still a map of neutrals).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pennant

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Arrows on tapes and slots tensored with spectators. -/
structure Port (X Y : Pennant P L G) (A B : R.Bundle) where
  tape (w : ℝ) : Mor ((X.T w).obj ⊗ₒ A.obj) ((Y.T w).obj ⊗ₒ B.obj)
  slot (w : ℝ) (f : Profile G) :
    Mor ((X.slot w f).obj ⊗ₒ A.obj) ((Y.slot w f).obj ⊗ₒ B.obj)

variable {X Y : Pennant P L G} {A B : R.Bundle}

/-- Port conditions relative to a reference label. -/
structure Port.Valid (a : X.Port Y A B) (l : t.Label G) : Prop where
  eval {w f} : 0 < w + X.shift → 0 < w + Y.shift → l.SlotOK 0 f →
    X.eval w f ⊗ₐ aid _ ≫ₐ a.slot w f = a.tape w ≫ₐ Y.eval w f ⊗ₐ aid _
  rad {p u w f} : p ∈ t.uses → u ≤ w → l.SlotOK 0 f →
    X.rad p u w f ⊗ₐ aid _ ≫ₐ a.slot w f =
      a.slot u f ≫ₐ Y.rad p u w f ⊗ₐ aid _

def Map.port (a : X.Map Y) (b : Mor A.obj B.obj) : X.Port Y A B where
  tape w := a.tape w ⊗ₐ b
  slot w f := a.slot w f ⊗ₐ b

theorem Map.Valid.port {a : X.Map Y} {l : t.Label G} (ha : a.Valid l) (b : Mor A.obj B.obj) :
    (a.port b).Valid l where
  eval hx hy hf := by rw [Map.port]; simp only [← tMap_seq, ha.eval hx hy hf,
    Mor.aid_seq, Mor.seq_aid]
  rad hp huw hf := by rw [Map.port]; simp only [← tMap_seq, ha.rad hp huw hf,
    Mor.aid_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.FundamentalCurve.Pennant
