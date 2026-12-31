module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Kick
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.String.KiteString

/-! Kite implementation and string tariff -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

open Tube

variable {s r : Stamp M} (w : Kite M s r)

/-- Kite override path. -/
def kiteRoad : Road s.batch r.batch :=
  (.trans (.atom w.la) (.trans (.symm (.atom w.lm))
    (.trans (.atom w.rm) (.symm (.atom w.rb)))))

omit [Serre.Available.{0}] in
theorem all_kiteRoad (P : Tour.License (Tape M)) : (kiteRoad w).All P ↔ w.Rig P :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩⟩

omit [Serre.Available.{0}] in
theorem kiteFee {C : Ac.{0}} [Abel C] (m : Tour.Model (Tape M) C)
    (u : Kite.String (m.obj s.batch) (m.obj r.batch) (m.obj w.mid)
      (m.obj w.left) (m.obj w.right))
    (la : m.edge w.la = u.la.hom) (lm : m.edge w.lm = u.lm.hom)
    (rb : m.edge w.rb = u.rb.hom) (rm : m.edge w.rm = u.rm.hom) :
    (kiteRoad w).fee m = u.iso.hom ∧ (kiteRoad w).symm.fee m = u.iso.inv := by
  have h : (kiteRoad w).Valid m :=
    ⟨by simp only [Tour.All]; rw [la]; exact ⟨u.la.hom_isIso⟩,
     by simp only [Tour.All]; rw [lm]; exact ⟨u.lm.hom_isIso⟩,
     by simp only [Tour.All]; rw [rm]; exact ⟨u.rm.hom_isIso⟩,
     by simp only [Tour.All]; rw [rb]; exact ⟨u.rb.hom_isIso⟩⟩

  let cat {x y : C} (i : IsoA x y) : x ≅ y := ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩
  have e : (kiteRoad w).eval m h = cat u.iso := by
    have a : (Tour.atom w.la).eval m h.1 = cat u.la := Iso.ext la
    have b : (Tour.atom w.lm).eval m h.2.1 = cat u.lm := Iso.ext lm
    have c : (Tour.atom w.rm).eval m h.2.2.1 = cat u.rm := Iso.ext rm
    have d : (Tour.atom w.rb).eval m h.2.2.2 = cat u.rb := Iso.ext rb
    exact congrArg₂ Iso.trans a (congrArg₂ Iso.trans (congrArg Iso.symm b)
      (congrArg₂ Iso.trans c (congrArg Iso.symm d)))
  rw [Tour.fee_eq _ _ h, Tour.fee_eq (kiteRoad w).symm _ h]
  exact ⟨congrArg Iso.hom e, congrArg Iso.inv e⟩

