module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.BUPSlide

/-!
# Carrying camera actions across a bare admission

This does not require lit actions or even a choice of guest. The
common spool, on a common Years frame, is essential to the proof.
Compatibility is up to natural isomorphism (`Slide`), not
monoidally.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
open Emission Supply DG

class WinchLaw : Prop where
  slide {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F G : Face} {m n : f.records I}
    {c : Seal.Mode} {a : Focus (f.bare U F m c)} {b : Focus (f.bare U G n c)}
    {e : Spool f U} {p q : (f.years I).Buttons} {s t : ℕ → ℕ} {d d' : Deck U} {r : ℝ} :
    (f.years I).Age U p s d F m → (f.years I).Age U q t d' G n →
    ((f.years I).stage U).Admission c F m G n r →
    (k : Camera e a) → (l : Camera e b) →
    k.showpiece.action.DSlide l.showpiece.action ((f.years I).next U c F m G n)

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F G : Face} {m n : f.records I}
    {c : Seal.Mode} {a : Focus (f.bare U F m c)} {b : Focus (f.bare U G n c)}
    {e : Spool f U} {p q : (f.years I).Buttons} {s t : ℕ → ℕ} {d d' : Deck U} {r : ℝ}

theorem WinchLaw.invite [WinchLaw] {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    (x : (f.years I).Age U p s d F m) (y : (f.years I).Age U q t d' G n)
    (sale : ((f.years I).stage U).Admission c F m G n r)
    (k : Camera e a) (l : Camera e b) (j : TFun N f.H) :
    (k.invite j).DSlide (l.invite j) ((f.years I).next U c F m G n) :=
  (WinchLaw.slide x y sale k l).on_rep.restrict _

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
