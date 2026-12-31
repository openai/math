module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FundAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Debt

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Access to bank relations for bare seed objects

At a target grain we give an isomorphic object that reads as the grain,
carrying the desired kernel to the fund cut. We also realize all legal
shots into it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory Flight Pair
open scoped Ac

variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
open PIT
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable (s : Sky ι D E) (F : C ⥤ D)
variable (b : Farm M) (z : AF b.G E)

abbrev ReadsAt (X : C) (g : Grain M.N) :=
  IsoA (s.val 0 (F.obj X)) (z (b.val (b.whole g)))

/-- Transfer between seed objects carrying a cut. -/
def SameCut (X : C) (K : Sb (s.val 0 (F.obj X)))
    (Y : C) (L : Sb (s.val 0 (F.obj Y))) : Prop :=
  ∃ i : X ≅ Y, (s.map 0 (F.map i.hom)).push K = L

def ShootsTo {Y g} (i : ReadsAt s F b z Y g) : Prop :=
  ∀ a, b.Seed a b.c → ∀ f : b.hedge.Arrow a g,
    ∃ V, s.Bright (F.obj V) ∧ ∃ (j : ReadsAt s F b z V a) (v : V ⟶ Y),
      s.map 0 (F.map v) ≫ₐ i.hom = j.hom ≫ₐ z.map (b.map (b.carry f.shoot))


variable {s F b z} {X : C} {K : Sb (s.val 0 (F.obj X))}

def stepIso {Y Z : D} (i : Y ≅ Z) (v) :
    IsoA (s.val v Y) (s.val v Z) where
  hom := s.map v i.hom
  inv := s.map v i.inv
  hom_inv := by rw [← AF.onTri_comp,i.hom_inv_id]; exact AF.map_aid _ _
  inv_hom := by rw [← AF.onTri_comp,i.inv_hom_id]; exact AF.map_aid _ _

theorem backs [FundAPI] (h : b.Stable) (hz : z.Scales 1) {k : ℝ}
    (all : ∀ g, b.Seed g b.x →
      ∃ (Y : C) (L : Sb (s.val 0 (F.obj Y))),
        SameCut s F X K Y L ∧ s.Lit 0 (F.obj Y) ∧
        ∃ (i : ReadsAt s F b z Y g) (f : b.Fund k g),
          ShootsTo s F b z i ∧ i.hom.push L = z.sub f.cut) :
    Backs s F X K (k * b.h) := by
  intro p x T t q e
  have d : (AF.id E).Scales 1 := ⟨.id _, fun _ => (one_mul _).symm, zero_le_one⟩
  refine FundAPI.relates (k := k) h p d one_pos hz x t ?_ (by simp)
  intro g hg
  obtain ⟨Y,L,⟨u,cut⟩,y,i,f,shoot,key⟩ := all g hg
  have m v : (s.map v (F.map u.hom)).Monic := (stepIso (s := s) (F.mapIso u) v).hom_monic
  refine ⟨f, ⟨_, (m 0).seq i.hom_monic⟩, ?_, ?_⟩
  · dsimp only
    rw [AF.id_sub,e,Mor.seq_push,cut,key]
  · intro a ha f ε he
    obtain ⟨V,br,j,v,eq⟩ := shoot a ha f
    refine ⟨V,Y, ⟨_, j.hom_monic⟩, ⟨_,i.hom_monic⟩, v, u.hom,
      br, y, fun _ _ => m _, rfl, eq, ?_⟩
    exact ((len E).iso j).symm.trans_le (le_add_of_nonneg_right he.le)




section
omit [Measured E] [Serre.Available.{0}]
variable {Y Z : C} {L : Sb (s.val 0 (F.obj Y))} {N : Sb (s.val 0 (F.obj Z))}

theorem SameCut.refl : SameCut s F X K X K := by
  refine ⟨.refl _, ?_⟩
  rw [Iso.refl_hom, F.map_id, show s.map 0 (𝟙 _) = aid _ from AF.map_aid _ _, Mor.aid_push]

theorem SameCut.symm (h : SameCut s F X K Y L) : SameCut s F Y L X K := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i.symm, ?_⟩
  rw [Iso.symm_hom, ← Mor.seq_push, ← AF.onTri_comp, ← F.map_comp, i.hom_inv_id, F.map_id]
  change (s.map 0 _).push _ = K
  rw [show s.map 0 (𝟙 _) = aid _ from AF.map_aid _ _, Mor.aid_push]

theorem SameCut.trans (h : SameCut s F X K Y L) (h' : SameCut s F Y L Z N) :
    SameCut s F X K Z N := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := h'
  exact ⟨i ≪≫ j, by rw [Iso.trans_hom,F.map_comp, ← Mor.seq_push, ← AF.onTri_comp]⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
