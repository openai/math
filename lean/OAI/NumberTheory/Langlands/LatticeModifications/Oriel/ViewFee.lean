module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Aim
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Settle

/-! # Fee vault sighting -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac



section
variable {C : TriCat.{0}} {E : Ac.{0}} (H : AF C.ac E)

private abbrev read {X Y : C} (f : X ⟶ Y) := H.map (C.packMor f)

abbrev imRead {X Y : C} (i : X ≅ Y) :=
  H.iso (show IsoA (C.pack X) (C.pack Y) from ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩)

private lemma rect {A B D L : C} {f : A ⟶ B} {g : B ⟶ L} {u : A ⟶ D} {v : D ⟶ L}
    (h : f ≫ g = u ≫ v) :
    read H f ≫ₐ read H g = read H u ≫ₐ read H v :=
  (H.map_seq _ _).symm.trans ((congrArg (read H) h).trans (H.map_seq _ _))

private lemma observe [Abel E] {A B D L : C} {f : A ⟶ B} {g : B ⟶ L} {v : D ⟶ L}
    (h : Same (f ≫ g) v) :
    (read H g).push (read H f).range = (read H v).range := by
  obtain ⟨i,e⟩ := h
  have t : (read H i.hom).Epic := (imRead H i).hom_epic
  rw [← Mor.range_seq,rect H e,Mor.range_seq,t.range,Mor.push_top]

end


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false

namespace Rig

variable (r : Rig t U F a m b s c z d)

variable {w w' : (x.scene U F m).seed.Obj} {y y' : ℚ}
  {p : knot t U F a m}
  (f : (x.scene U F m).seed.edge w w')
  (h : Bino w y p) (h' : Bino w' y' p)


variable {E : Ac.{0}} [Abel E] [Measured E]

namespace Ride
variable {r} (o : r.Ride E)


abbrev box (w) := o.sky.val 0 (r.obj.obj w)

abbrev send := o.sky.map 0 (r.obj.map f)

variable [PackLaw]

abbrev purse := wallet r.Y r.silver_display o.H

lemma purse_scales : o.purse.Scales 1 := wallet_scales _ _ r.good o.h

variable (i : r.Lens (0+o.q) p)

abbrev openBox : IsoA (o.box w) (o.purse (r.cell h)) := imRead _ (r.aim h i)

lemma opening :
    o.send f ≫ₐ (o.openBox h' i).hom =
      (o.openBox h i).hom ≫ₐ o.purse.map (r.shot f h h') :=
  rect _ (r.aim_map f h h' i)

lemma fee_open (hy : 0 ≤ y)
    {ρ : Receipts (x.machine m) (purchase w p).box} (v : Receipts.Valid U ρ) :
    (o.openBox h i).hom.push (o.range w hy) = o.purse.sub (r.fee h ρ) :=
  observe _ (r.aim_edge h i hy _ v)

end Ride
end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
