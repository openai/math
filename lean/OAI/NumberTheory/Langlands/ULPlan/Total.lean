module
public import OAI.NumberTheory.Langlands.CatLimit

/-! # Sequences with fallback for inadmissible objects -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]
variable (X Y : ∀ i, C i)

open Classical in
def totalObj : P.cat := if h : P.ok X then P.obj X h else 0

theorem totalObj_eq (h : P.ok X) : P.totalObj X = P.obj X h := by
  rw [totalObj, dite_eq_left h]

def totalIso (h : P.ok X) : IsoA (P.totalObj X) (P.obj X h) :=
  IsoA.ofEq (P.totalObj_eq X h)

open Classical in
def totalMap (f : ∀ i, Mor (X i) (Y i)) :
    Mor (P.totalObj X) (P.totalObj Y) :=
  if h : P.ok X ∧ P.ok Y then
    (P.totalIso X h.1).hom ≫ₐ P.map (P.obj X h.1) (P.obj Y h.2) f ≫ₐ
      (P.totalIso Y h.2).inv
  else 0

theorem totalMap_hom (a : P.ok X) (b : P.ok Y) (f : ∀ i, Mor (X i) (Y i)) :
    P.totalMap X Y f ≫ₐ (P.totalIso Y b).hom =
      (P.totalIso X a).hom ≫ₐ P.map (P.obj X a) (P.obj Y b) f := by
  rw [totalMap, dite_eq_left (And.intro a b), Mor.seq_assoc, Mor.seq_assoc,
    IsoA.inv_hom, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ULPlan
