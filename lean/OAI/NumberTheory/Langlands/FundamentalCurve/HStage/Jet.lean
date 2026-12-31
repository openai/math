module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GradeJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Nonempty
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Jet functor between horizontal stages

Paper 2 fc:ht:slot, fc:orb:jet.
The functor from S to T for ambient label l, sample s,
and grade D at width w, profiles a ≤ b:

* `S.jet T l s w a b : AddMap S.H T.H` (totalized).
* `jetBase` comparison on wires from functor to wire ⊗ D.
* `jetCut` action on wire cuts (in wire ⊗ D).
* `HasJet`, `JetValid`: existence, correctness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)

/-- Coefficient functor. -/
@[instance_reducible] def coeff (D : S.H.Bundle) : AF W.N S.H.B :=
  S.F.toAF.seq (tRight (D : S.H.B))

/-- Comparison type. -/
abbrev CoeffComp (D : T.H.Bundle) (j : AddMap S.H T.H) :=
  AT (S.F.toAF.seq j.bundleAF) (T.coeff D)

variable {S T} in
/-- Action on wire cuts. -/
def coeffCut {D} {j : AddMap S.H T.H} (c : S.CoeffComp T D j) {X : W.N}
    (p : (S.F.bundle X).Cut) :
    ((T.F.bundle X).tensor D).Cut :=
  (T.H.gen.map (c.app X)).push (j.g.sub p)

/-- Compare realized coefficient to ambient coefficient.
The argument `u` is the realization arrow. -/
def realizeCoeff (D : S.H.Bundle) (E : R.Bundle)
    (u : Mor (S.realize.c D.obj) E.obj) (X : W.N) :
    Mor (S.realize.c ((S.F.bundle X).tensor D).obj) ((W.ofN X).tensor E).obj :=
  (S.realize.tc.mul _ _).inv ≫ₐ ((S.realize.ciso X).hom ⊗ₐ u)

/-- Realize a coefficient cut. -/
def realizeCoeffCut (D : S.H.Bundle) (E : R.Bundle)
    (u : Mor (S.realize.c D.obj) E.obj) {X : W.N}
    (p : ((S.F.bundle X).tensor D).Cut) :
    ((W.ofN X).tensor E).Cut :=
  ((S.realize.bundle ((S.F.bundle X).tensor D)).map ((W.ofN X).tensor E)
    (S.realizeCoeff D E u X)).push (S.realize.g.sub p)

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)
  (w : ℝ) (a b : Profile G)

/-- Realize a grade cut. -/
def realizeGradeCut {X : W.N} :
    ((S.F.bundle X).tensor ((S.slots l).grade w a b)).Cut →
      ((W.ofN X).tensor (l.slots.grade w a b)).Cut :=
  S.realizeCoeffCut _ _ (S.realizeGrade l w a b)

/-- Correctness of a candidate jet functor. -/
structure JetValid (j : AddMap S.H T.H)
    (c : S.CoeffComp T ((T.slots l).grade w a b) j) : Prop where
  base (X) : (c.app X).IsIso
  rank (Y : S.H.G) : T.H.rank (j.g Y) = t.mult * (b.mass - a.mass) * S.H.rank Y
  affine : j.Affine (t.mult * (b.moment - a.moment)) ((T.slots l).grade w a b).deg
  cut {X : W.N} (p : (S.F.bundle X).Cut) :
    T.realizeGradeCut l w a b (coeffCut c p) =
      l.gradeJet s w a b (W.ofN X) (S.realize.cut p)

/-- The fixed data. -/
@[no_expose] def jetData (s : Sample P G) (w : ℝ) (a b : Profile G) :
    Σ j, S.CoeffComp T ((T.slots l).grade w a b) j :=
  open Classical in
  if h : ∃ j c, S.JetValid T l s w a b j c then
    ⟨h.choose, h.choose_spec.choose⟩
  else ⟨Classical.choice (AddMap.exists_map _ _), 0⟩

/-- Horizontal jet functor. -/
def jet : AddMap S.H T.H := (S.jetData T l s w a b).1

/-- Comparison on wires. -/
def jetComp : S.CoeffComp T ((T.slots l).grade w a b) (S.jet T l s w a b) :=
  (S.jetData T l s w a b).2

/-- Comparison on a wire. -/
def jetBase (X : W.N) :
    Mor ((S.jet T l s w a b).c (S.F.bundle X).obj)
      ((T.F.bundle X).tensor ((T.slots l).grade w a b)).obj :=
  T.H.obj.map ((S.jetComp T l s w a b).app X)

/-- Action on a wire cut. -/
def jetCut {X : W.N} :
    (S.F.bundle X).Cut → ((T.F.bundle X).tensor ((T.slots l).grade w a b)).Cut :=
  coeffCut (S.jetComp T l s w a b)

/-- Correctness of the jet functor. -/
def HasJet := S.JetValid T l s w a b (S.jet T l s w a b) (S.jetComp T l s w a b)

variable {S T l s w a b}

theorem hasJet_of_valid {j c} (h : S.JetValid T l s w a b j c) :
    S.HasJet T l s w a b := by
  have h' : ∃ j c, S.JetValid T l s w a b j c := ⟨_,_,h⟩
  unfold HasJet jetComp jet
  rw [jetData, dite_eq_left h']
  exact h'.choose_spec.choose_spec

theorem HasJet.valid (h : S.HasJet T l s w a b) :
    S.JetValid T l s w a b (S.jet T l s w a b) (S.jetComp T l s w a b) :=
  h

theorem HasJet.baseIso (h : S.HasJet T l s w a b) (X) :
    (S.jetBase T l s w a b X).IsIso :=
  T.H.obj.map_isIso (h.valid.base X)

theorem HasJet.realize_cut (h : S.HasJet T l s w a b) {X : W.N} (p : (S.F.bundle X).Cut) :
    T.realizeGradeCut l w a b (S.jetCut T l s w a b p) =
      l.gradeJet s w a b (W.ofN X) (S.realize.cut p) :=
  h.valid.cut p

/-- Jet as a based map. -/
@[instance_reducible] def HasJet.based (h : S.HasJet T l s w a b) :
    BasedAddMap S.F.toAF (T.coeff ((T.slots l).grade w a b)) where
  toAddMap := S.jet T l s w a b
  iso := ⟨fun X => (h.valid.base X).iso, fun u => (S.jetComp T l s w a b).natural u⟩

theorem HasJet.based_cut (h : S.HasJet T l s w a b) {X : W.N} (p : (S.F.bundle X).Cut) :
    h.based.cut p = S.jetCut T l s w a b p := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
