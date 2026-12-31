module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram.Glint.Buff
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Sparks suffice

If the channel laws hold at each grain, all multi-grain emissions
behave correctly.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust
open Function (update)

namespace Gram

variable {α : Type} [DecidableEq α] {d : Finset α → ℕ+}
variable {N : Ac.{0}} [Tensor N]
variable {m : Mill N α} (g : Gram m d)

/-- Projection laws at one grain. -/
public structure Spark (j : Finset α) (e : Mor (m.car {j}) (m.car {j})) : Prop where
  iso : (bipro.lift (g.projOne j)).IsIso
  test (k) : e ≫ₐ (g.notch j).proj k =
    if k = 0 then (g.notch j).proj k else 0
  low (k) : m.turn {j} j false ≫ₐ m.b.v j ◁ₐ (g.notch j).proj k =
    (g.notch j).proj k ≫ₐ (g.notch j).line none
  high (k) : m.turn {j} j true ≫ₐ m.b.v j ◁ₐ (g.notch j).proj k =
    if k = 0 then ∑ q, (g.notch j).proj q ≫ₐ (g.notch j).line (some q)
    else 0

namespace Spark

variable {B : Finset α} (v : m.Valid B)
variable {c : Cell α} {j : Finset α} (h : c.G ⊆ B.powerset) (s : j ∈ c.G)

def split :
    IsoA (m.car {j} ⊗ₒ m.car (c.G \ {j})) (m.car c.G) :=
  (v.rotor.strong.mul_iso (cat_sdiff (Finset.singleton_subset_iff.mpr s)) h).iso

lemma kernel (x) :
    (split v h s).hom ≫ₐ g.proj c.G x =
      (g.notch j).proj (x j) ⊗ₐ g.proj (c.G \ {j}) x ≫ₐ (g.sew s).hom := by
  calc
    _ = g.proj {j} x ⊗ₐ g.proj (c.G \ {j}) x ≫ₐ g.book.mul _ _ c.G :=
      g.proj_mul v x (cat_sdiff (Finset.singleton_subset_iff.mpr s)) h
    _ = _ := by
      rw [g.proj_single v x (h s), projOne]
      have a : (g.sew s).hom = (g.one j).hom ▷ₐ _ ≫ₐ g.book.mul _ _ c.G := rfl
      rw [a]
      strings

lemma left (k) :
    (split v h s).hom ≫ₐ m.turn c.G j k =
      RotorSet.pad (m.turn {j} j k) _ ≫ₐ m.b.v j ◁ₐ (split v h s).hom := by
  change m.r.book.mul _ _ c.G ≫ₐ _ = _ ≫ₐ _ ◁ₐ m.r.book.mul _ _ c.G
  unfold Mill.turn RotorSet.pad
  rw [raₐ% v.rotor.link (cat_sdiff (Finset.singleton_subset_iff.mpr s))
    h (Finset.mem_singleton_self _)]
  strings

lemma right (k) :
    (g.sew s).hom ≫ₐ g.turn c.G j k =
      RotorSet.pad ((g.notch j).line k) _ ≫ₐ m.b.v j ◁ₐ (g.sew s).hom := by
  rw [turn, dite_eq_left s]
  exact RotorSet.carries_carry ..

def sleeve (r : Mor (m.car (c.G \ {j})) (g.car (c.G \ {j}))) :
    Mor (m.car {j}) (m.b.v j ⊗ₒ (g.notch j).X) →+
      Mor (m.car c.G) (m.b.v j ⊗ₒ g.car c.G) where
  toFun f := (split v h s).inv ≫ₐ f ⊗ₐ r ≫ₐ (tAssoc ..).hom ≫ₐ m.b.v j ◁ₐ (g.sew s).hom
  map_zero' := by simp
  map_add' := by simp [add_tMap, Mor.add_seq, Mor.seq_add]

lemma sleeve_left (k) (x) :
    m.turn c.G j k ≫ₐ m.b.v j ◁ₐ g.proj c.G x =
      sleeve g v h s (g.proj _ x)
        (m.turn {j} j k ≫ₐ m.b.v j ◁ₐ (g.notch j).proj (x j)) := by
  apply (split v h s).hom_isIso.cancel_left.mp
  simp only [sleeve, AddMonoidHom.coe_mk, ZeroHom.coe_mk, IsoA.hom_inv_seq]
  rw [raₐ% left v h s, ← wl_seq, kernel, RotorSet.pad]
  strings

lemma sleeve_right (k) (x) :
    g.proj c.G x ≫ₐ g.turn c.G j k =
      sleeve g v h s (g.proj _ x)
        ((g.notch j).proj (x j) ≫ₐ (g.notch j).line k) := by
  apply (split v h s).hom_isIso.cancel_left.mp
  simp only [sleeve, AddMonoidHom.coe_mk, ZeroHom.coe_mk, IsoA.hom_inv_seq]
  rw [raₐ% kernel, right, RotorSet.pad]
  strings

def cap (c : Cell α) (j) :
    Mor (m.car c.G) (m.b.v j ⊗ₒ g.car c.G) →+
      Mor (m.term c.A c.G) (g.term (c.A ∪ j) c.G) where
  toFun f := m.b.v c.A ◁ₐ f ≫ₐ (tAssoc ..).inv ≫ₐ m.b.mul c.A j (c.A ∪ j) ▷ₐ _
  map_zero' := by simp
  map_add' := by simp [tMap_add, Mor.add_seq]

lemma cap_left (c : Cell α) (j k x) :
    m.emit c.A (c.A ∪ j) c.G j k ≫ₐ g.focus (c.A ∪ j) c.G x =
      cap g c j (m.turn c.G j k ≫ₐ m.b.v j ◁ₐ g.proj c.G x) := by
  unfold Mill.emit focus
  simp only [cap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  strings

lemma cap_right (c : Cell α) (j k x) :
    g.focus c.A c.G x ≫ₐ g.emit c j k =
      cap g c j (g.proj c.G x ≫ₐ g.turn c.G j k) := by
  unfold emit focus
  simp only [cap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  strings

variable (e : ∀ H : Finset (Finset α), Finset α → Mor (m.car H) (m.car H))
variable (evidence : ∀ j ∈ B.powerset, g.Spark j (e {j} j))

include v evidence

public theorem covers {H} (h : H ⊆ B.powerset) :
    Covers H (g.proj H) :=
  Spatter.covers v.rotor.strong (g.strong _) (fun _ => 0) g.projOne
    (fun j s => (evidence j (h s)).iso) h

include h

lemma update_rest (x : Dot d) (q) :
    g.proj (c.G \ {j}) (update x j q) = g.proj (c.G \ {j}) x := by
  apply (covers g v e evidence (Finset.sdiff_subset.trans h)).reads
  intro i hi
  have n := Finset.mem_sdiff.mp hi
  exact Function.update_of_ne (fun r => n.2 (Finset.mem_singleton.mpr r)) ..

public theorem glint
    (move : ∀ j ∈ c.G, m.r.book.mul {j} (c.G \ {j}) c.G ≫ₐ e c.G j =
      e {j} j ▷ₐ _ ≫ₐ m.r.book.mul {j} (c.G \ {j}) c.G) :
    g.Glint c (fun j => m.b.v c.A ◁ₐ e c.G j) where
  covers := covers g v e evidence h
  low j m' x := by
    rw [cap_left, sleeve_left g v h m', cap_right,
      sleeve_right g v h m', (evidence j (h m')).low]
  high j m' x := by
    rw [cap_left, sleeve_left g v h m', (evidence j (h m')).high]
    split
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [cap_right, sleeve_right g v h m', update_rest g v h e evidence, Function.update_self]
    · rw [map_zero, map_zero]
  test j m' x := by
    have a : e c.G j ≫ₐ g.proj c.G x = if x j = 0 then g.proj c.G x else 0 := by
      have a : (split v h m').hom ≫ₐ e c.G j =
          e {j} j ▷ₐ _ ≫ₐ (split v h m').hom := move j m'
      apply (split v h m').hom_isIso.cancel_left.mp
      rw [raₐ% a, kernel, raₐ% tMap_seq_tMap, (evidence j (h m')).test, Mor.aid_seq]
      split
      · rw [kernel]
      · simp
    unfold focus
    rw [← wl_seq, a]
    split
    · rfl
    · simp

end Spark

end Gram

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
