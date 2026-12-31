module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Scanner on a leased studio -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Filter

namespace Scan

variable {C A T D : Type*}
  [Category* C] [Category* A] [Category* T] [Category* D] {G : Graph}
  {x : G.Rep C} {y : G.Rep D} {R : Roll G T A} (F : D ⥤ C) (e : y.post F ≅ x)

private def pull (s : Scan x R) : Scan y R where
  sees {i j} t f := s.sees t (e.inv.app i ≫ F.map f ≫ e.hom.app j)

open Preadditive

variable [Preadditive C] [Preadditive A] [Preadditive D]
  [F.Additive] [F.IsEquivalence]

include e in
theorem pull_detects {l : Filter T} {s : Scan x R} (h : s.Detects l) :
    ∃ s' : Scan y R, s'.Detects l := by
  refine ⟨s.pull F e, ?_⟩
  have l' i : e.inv.app i ≫ e.hom.app i = 𝟙 _ := (Graph.Rep.isoAt e i).inv_hom_id
  have r' i {X : C} (a : _ ⟶ X) :
      e.hom.app i ≫ e.inv.app i ≫ a = a := (Graph.Rep.isoAt e i).hom_inv_id_assoc a
  constructor
  · constructor
    · intro i t b
      simpa [pull,l'] using h.refl b
    · intro i j a t b c
      have k : F.map (y.map a) ≫ e.hom.app j = e.hom.app i ≫ x.map a :=
        e.hom.naturality a
      simp only [pull]
      rw [k, ← Category.assoc,l',Category.id_comp]
      exact h.stroke a b c
    · intro i j t b c
      simp [pull]
      exact h.zero b c
    · intro i j t f g a b u v
      simp only [pull,F.map_add,add_comp,comp_add] at *
      exact h.add u v
    · intro i j k t f g a b u v
      simp only [pull,F.map_comp] at *
      simpa [r'] using h.seq u v
    · intro i j t f a u
      simpa [pull] using! h.inv (f := (Graph.Rep.isoAt e i).symm ≪≫ F.mapIso f ≪≫ Graph.Rep.isoAt e j) u
  · exact h.live
  · intro i j f g u
    apply F.map_injective
    apply (cancel_mono (Graph.Rep.isoAt e j).hom).mp
    apply (cancel_epi (Graph.Rep.isoAt e i).inv).mp
    exact h.eq u
  · intro i j f u
    let a := Graph.Rep.isoAt e i
    let b := Graph.Rep.isoAt e j
    have : IsIso (a.inv ≫ F.map f ≫ b.hom) := h.iso u
    have k : IsIso (a.hom ≫ (a.inv ≫ F.map f ≫ b.hom) ≫ b.inv) :=
      by infer_instance
    have : IsIso (F.map f) := by simpa using k
    exact isIso_of_reflects_iso _ F

end Scan

theorem Licence.Lease.scan [CanvasLaw]
    {ι : Type} {U : Studio ι} {L : Lab ι} {b : ℕ} {m : Seal.Mode}
    {V : Lab.Venue L} {g : U.seed.Rep V.C.Obj}
    (p : Lease U L b m V g) :
    ∃ f : Scan g U.roll, f.Detects U.test.high := by
  obtain ⟨s,h⟩ := p.1.scan m
  obtain ⟨e,_,⟨i⟩⟩ := p.forward
  exact Scan.pull_detects e.hom.h i h

end OAI.NumberTheory.Langlands.LatticeModifications
