module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Transmission
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.View.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# Graded transmission theorem API

Chamber L7 neutral-chart step of Paper 8. Not a main theorem by itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Arith Filter

/-- Wet translation commutes with grading. -/
structure Translate {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base}
    (Y : Target V B) : Prop where
  translate_wet {w} : 0 ≤ w → ∀ p {a b c d} (e : width a b = width c d) x,
    (B.prime p).translate e _ (Y.wet w p a b x) =
      Y.wet w p c d (fun i => ((A i).prime p).translate e _ (x i))

/-- Main API for this step: graded transmission to the prescribed final base. -/
class API : Prop where
  grade {I : Type} {A : I → Base} (U : UFrame I) (V : ∀ i, View (A i))
    (B : Base) (S : Source V) [∀ i, (A i).Valid] [B.Valid]
    (r : Base.Relay U A B)
    (hv : ∀ᶠ i in U.f, (V i).Good)
    (hs : S.Balanced U) :
    ∃ Y : Target V B, Transmission U S Y ∧ Translate Y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
