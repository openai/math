module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Vertical watch excess commutes with the lower leg
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {α : Type} {m : Mill K α} (k : Key m)
    {A D : Finset α} {U : Finset (Finset α)} {j : Finset α}

private lemma shift {Y C X X' : K} {u : Mor C (Y ⊗ₒ C)} {p q : Mor C C}
    (h : p ≫ₐ u = u ≫ₐ Y ◁ₐ q) (m : Mor (X ⊗ₒ Y) X') :
    let a := X ◁ₐ u ≫ₐ (tAssoc ..).inv ≫ₐ m ▷ₐ C
    X ◁ₐ p ≫ₐ a = a ≫ₐ X' ◁ₐ q := by
  dsimp only
  rw [← Mor.seq_assoc,tMap_seq_tMap,h,Mor.aid_seq]
  have hn := tAssoc_inv_nat (aid X) (aid Y) q
  rw [tMap_aid] at hn
  rw [show X ◁ₐ (u ≫ₐ _) = X ◁ₐ u ≫ₐ X ◁ₐ Y ◁ₐ q by rw [tMap_seq_tMap,Mor.aid_seq],
      Mor.seq_assoc,← Mor.seq_assoc (X ◁ₐ Y ◁ₐ q),hn]
  simp [tMap_seq_tMap]

private lemma commute (h : (k.pin U j).Sharp) :
    k.select A U j ≫ₐ m.emit A D U j false =
      m.emit A D U j false ≫ₐ k.select D U j :=
  shift h.stay _

private lemma hit (h : (k.pin U j).Sharp) :
    m.emit A D U j true = m.emit A D U j true ≫ₐ k.select D U j := by
  have h' : aid _ ≫ₐ m.turn U j true = m.turn U j true ≫ₐ _ ◁ₐ k.e U j := by
    rw [Mor.aid_seq]
    exact h.hit.symm
  simpa only [tMap_aid,Mor.aid_seq] using! shift h' (m.b.mul A j D)

namespace Key

variable [DecidableEq α] (c : Cell α)

def shadows : Mor (m.cell c).row (m.cell c).row :=
  bipro.map fun a => aid _ - k.select (c.A ∪ a.j) c.G a.j

def surcharge (m : Mill K α) (c : Cell α) : Mor (extra m c) (m.cell c).row :=
  bipro.map fun a => (m.cell c).leg a false

omit [Tensor K] in
private lemma trim {Z X Y : K} {p : Mor X X} {q : Mor Y Y} {f g : Mor X Y}
    (hf : p ≫ₐ f = f ≫ₐ q) (hg : g = g ≫ₐ q) (a b : Mor Z X) :
    (a ≫ₐ (aid _ - p)) ≫ₐ f = (a ≫ₐ f - b ≫ₐ g) ≫ₐ (aid _ - q) := by
  simp only [Mor.sub_seq,Mor.seq_assoc]
  rw [Mor.seq_sub f,Mor.seq_sub g]
  rw [Mor.seq_aid,Mor.seq_aid,← hg,sub_self,Mor.seq_zero,sub_zero,hf,Mor.aid_seq]

lemma gate {B} (hc : c.Fits B) (hk : k.Good B) :
    bipro.lift (watch k c) ≫ₐ surcharge m c = (m.cell c).d ≫ₐ k.shadows c := by
  apply bipro.ext_in
  intro a
  erw [surcharge,shadows,Mor.seq_assoc,Mor.seq_assoc,bipro.map_proj,bipro.map_proj,
    ← Mor.seq_assoc, ← Mor.seq_assoc (m.cell c).d,
    bipro.lift_proj,Problem.d_proj,watch]
  have st := hk.sharp hc.grains a.mates.mem
  have l : k.select c.A c.G a.j ≫ₐ (m.cell c).leg a false =
    (m.cell c).leg a false ≫ₐ k.select (c.A ∪ a.j) c.G a.j := commute k st
  have r : (m.cell c).leg a true =
    (m.cell c).leg a true ≫ₐ k.select (c.A ∪ a.j) c.G a.j := hit k st
  exact trim l r _ _

end Key

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
