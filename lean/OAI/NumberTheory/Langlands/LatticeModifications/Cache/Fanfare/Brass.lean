module

public import OAI.NumberTheory.Langlands.LatticeModifications.Screening
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts.Wick

/-! # Awards in a Watts setting -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter
open DG PIT
open scoped Ac

noncomputable section

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}]

/-- A performance on a venue attested in the chosen setting
(i.e., acting on bare seeds as expected), with the passive
actors the threads. -/
def Awards (F : Folio M D ι) {s : F.Setting} (w : s.Watts)
    (e : Performance (F.venue L m).C F.thread) : Prop :=
  ∃ l Y r,
    (⟨s, l, Y, r, w.wick⟩ : F.Prompt L m F.thread).Lights e

section

variable {X Y : DGCat.{0}} [Stable X] [Stable Y]
  {A : Ac.{0}} [Tensor A]

/-- Action of a period respects an observation up to conjugacy. -/
def Conveys (e : Performance X A) (e' : Performance Y A)
    {a : A} (g : Mor a a) (q : Enh X Y) : Prop :=
  ∀ v : X.Obj, ∃ d : q.h.obj (e.action v a) ≅ e'.action (q.h.obj v) a,
    q.h.map (e.action.map (𝟙 v) g) ≫ d.hom =
      d.hom ≫ e'.action.map (𝟙 (q.h.obj v)) g

end

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
