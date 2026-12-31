module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Jacket

/-!
# Wearing a jacket
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {Y : K}

namespace Jacket

open Throw

private lemma via {X : K} {S S' : K} {f : Mor X S} {i : IsoA S S'}
    {x : Throw Y X} {y : Throw Y S} {y' : Throw Y S'}
    (h : Lax i.hom y y') (p : Lax (f ≫ₐ i.hom) x y') : Lax f x y := by
  simpa using p.seq h.inv

private lemma interchange {A : K} (x : Throw Y A) (B C D : K) :
    Lax (tInterchange A B C D).hom
      ((x.pad B).pad (C ⊗ₒ D)) ((x.pad C).pad (B ⊗ₒ D)) := by
  let i : IsoA (B ⊗ₒ C ⊗ₒ D) (C ⊗ₒ B ⊗ₒ D) :=
    (tAssoc ..).symm.trans (((tBraid ..).tensor (.refl D)).trans (tAssoc ..))
  exact (x.lax_assoc ..).seq ((x.lax_id.pad i.hom).seq (x.lax_assoc ..).inv)

variable {α : Type} {b : Book K α} (w : Jacket b)

def clad (x : Pitch b Y) : Pitch w.new Y :=
  fun H => ((x H).pad (w.pad.v H)).carry (w.out H).symm

lemma lax (x : Pitch b Y) (H) :
    Lax (w.out H).hom (w.clad x H) ((x H).pad _) :=
  (((x H).pad _).lax_carry (w.out H).symm).inv

lemma mask_id {x : Pitch b Y} {H} (e : (x H).mask = aid _) :
    (w.clad x H).mask = aid _ := by
  change (w.out H).hom ≫ₐ (x H).mask ▷ₐ _ ≫ₐ (w.out H).inv = aid _
  simp [e]

variable [DecidableEq α] {w} {F D : Finset α} {j : α}

lemma Good.clad {x : Pitch b Y} (g : Good F D w) (p : Pitch.Good F j x) :
    Pitch.Good F j (w.clad x) where
  sharp {H} s j := (w.lax x H).inv.transport (w.out H).inv_isIso (sharp_pad (p.sharp s j) _)
  joins {A B C} h s j := by
    apply via (w.lax x C)
    erw [g.hom.mul h s]
    exact ((w.lax x A).pad (w.out B).hom).seq
      ((interchange (x A) _ _ _).seq ((p.joins h s j).pad _))

private lemma same {A P A' : K} {i : IsoA A' (A ⊗ₒ P)}
    {x : Throw Y A} {y : Throw Y A'}
    (l : Lax i.hom y (x.pad _)) {u : Mor (tUnit K) P} (e : ArrowEq i.hom (add A u)) :
    ArrowEq y.emit x.emit := by
  cases e.src
  have k : Lax i.hom x (x.pad _) := by
    rw [e.eq]
    exact x.lax_unit.inv.seq (x.lax_id.pad u)
  obtain rfl := l.inv.unique i.inv_isIso k.inv
  exact .rfl

lemma Good.clad_same (g : Good F D w) (x : Pitch b Y) {A} (h : A ⊆ D) :
    ArrowEq (w.clad x A).emit (x A).emit :=
  (g.initial h).elim fun _ => same (w.lax x A)

end Jacket

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
