module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# An emission and selector on a fixed channel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K]

/-- Pointed version of a pin where we fix the carrier. -/
structure Throw (Y C : K) where
  emit : Mor C (bip Y Y ⊗ₒ C)
  mask : Mor C C

namespace Throw

open CategoryTheory.Langlands

variable {Y A B C D : K}

def pin (x : Throw Y A) : Pin Y := ⟨A,x.emit,x.mask⟩

def ofPin (x : Pin Y) : Throw Y x.carrier := ⟨x.emit,x.e⟩

abbrev Sharp (x : Throw Y A) := x.pin.Sharp

def Lax (f : Mor A B) (x : Throw Y A) (y : Throw Y B) :=
  RotorSet.Carries f x.emit y.emit ∧ x.mask ≫ₐ f = f ≫ₐ y.mask

variable {x : Throw Y A} {y : Throw Y B} {z : Throw Y C} {f : Mor A B} {g : Mor B C}

lemma pin_moves : Pin.Moves x.pin y.pin f ↔ Lax f x y :=
  ⟨fun h => ⟨h.emit,h.e⟩, fun h => ⟨h.1,h.2⟩⟩

lemma lax_id (x : Throw Y A) : Lax (aid _) x x :=
  ⟨RotorSet.carries_aid _,by simp⟩

lemma Lax.seq (h : Lax f x y) (k : Lax g y z) : Lax (f ≫ₐ g) x z :=
  ⟨h.1.seq k.1, by rw [raₐ% h.2,k.2,Mor.seq_assoc]⟩

lemma Lax.cancel (h : Lax f x y) (e : f.IsIso) (k : Lax (f ≫ₐ g) x z) : Lax g y z := by
  refine ⟨h.1.cancel e k.1,e.cancel_left.mp ?_⟩
  rw [← raₐ% h.2,k.2,Mor.seq_assoc]

lemma Lax.unique (h : Lax f x y) (e : f.IsIso) {y' : Throw Y B} (k : Lax f x y') : y = y' := by
  have h₁ := h.1.unique e k.1
  have h₂ := e.cancel_left.mp (h.2.symm.trans k.2)
  cases y; cases y'; simp_all

lemma Lax.inv {i : IsoA A B} (h : Lax i.hom x y) : Lax i.inv y x :=
  h.cancel i.hom_isIso (by simpa using lax_id x)

def carry (x : Throw Y A) (i : IsoA A B) : Throw Y B :=
  ⟨RotorSet.carry x.emit i, i.inv ≫ₐ x.mask ≫ₐ i.hom⟩

lemma lax_carry (x : Throw Y A) (i : IsoA A B) : Lax i.hom x (x.carry i) :=
  ⟨RotorSet.carries_carry ..,(i.hom_inv_seq _).symm⟩

def pad (x : Throw Y A) (D : K) : Throw Y (A ⊗ₒ D) := ofPin (x.pin.pad D)

lemma Lax.pad (h : Lax f x y) (k : Mor C D) : Lax (f ⊗ₐ k) (x.pad C) (y.pad D) := by
  refine ⟨h.1.tensor k,?_⟩
  change x.mask ▷ₐ C ≫ₐ _ = _ ≫ₐ y.mask ▷ₐ D
  rw [← tMap_seq,h.2,← tMap_seq]; simp

lemma lax_assoc (x : Throw Y A) (B C) :
    Lax (tAssoc A B C).hom ((x.pad B).pad C) (x.pad (B ⊗ₒ C)) :=
  ⟨RotorSet.carries_assoc .., tAssoc_nat₁ ..⟩

lemma lax_unit (x : Throw Y A) : Lax (tRUnit A).hom (x.pad _) x :=
  ⟨RotorSet.carries_runit .., tRUnit_nat ..⟩

private def leg (p : Mor (bip Y Y) Y) (x : Throw Y A) :=
  x.emit ≫ₐ p ▷ₐ A

private lemma Lax.leg (h : Lax f x y) (p : Mor (bip Y Y) Y) :
    f ≫ₐ y.leg p = x.leg p ≫ₐ Y ◁ₐ f := by
  rw [Throw.leg,Throw.leg,raₐ% show f ≫ₐ y.emit = _ from h.1, Mor.seq_assoc, ← tMap_seq,
    ← tMap_seq]
  simp

private lemma leg_pad (p : Mor (bip Y Y) Y) (x : Throw Y A) (B : K) :
    (x.pad B).leg p = x.leg p ▷ₐ B ≫ₐ (tAssoc ..).hom := by
  change (x.emit ▷ₐ B ≫ₐ _) ≫ₐ _ = _
  erw [leg, wr_seq, Mor.seq_assoc, Mor.seq_assoc, tAssoc_nat₁]
  rfl

private lemma sharp_iff : x.Sharp ↔
    (x.mask ≫ₐ x.leg bip.fst = x.leg bip.fst ≫ₐ Y ◁ₐ x.mask) ∧
    (x.leg bip.snd ≫ₐ Y ◁ₐ x.mask = x.leg bip.snd) :=
  ⟨fun h => ⟨h.stay,h.hit⟩, fun h => ⟨h.1,h.2⟩⟩

lemma Lax.transport (h : Lax f x y) (e : f.IsIso) (s : x.Sharp) : y.Sharp := by
  obtain ⟨stay,hit⟩ := sharp_iff.mp s
  apply sharp_iff.mpr
  constructor <;> apply e.cancel_left.mp
  · rw [← raₐ% h.2,h.leg,raₐ% stay,raₐ% h.leg,← wl_seq,← wl_seq,h.2]
  rw [raₐ% h.leg,h.leg,← wl_seq,← h.2,wl_seq,← Mor.seq_assoc,hit]

lemma sharp_pad (s : x.Sharp) (D : K) : (x.pad D).Sharp := by
  obtain ⟨stay,hit⟩ := sharp_iff.mp s
  apply sharp_iff.mpr
  rw [leg_pad,leg_pad,show (x.pad D).mask = x.mask ▷ₐ D from rfl,
    Mor.seq_assoc, Mor.seq_assoc,← tAssoc_nat₂]
  constructor
  · rw [← Mor.seq_assoc, ← wr_seq, stay, wr_seq,Mor.seq_assoc]
  rw [← Mor.seq_assoc,← wr_seq,hit]

end Throw

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
