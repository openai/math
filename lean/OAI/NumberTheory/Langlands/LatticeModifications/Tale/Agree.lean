module
public import OAI.NumberTheory.Langlands.ActionA.Move
public import OAI.NumberTheory.Langlands.ActionA.ModData
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Comparing action-preserving viewings along a move -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open scoped Ac

variable {A C D E : Ac} [Tensor A]
  {s : ActionA C A} {t : ActionA D A} {u : ActionA E A}
  {F : AF C D}
  (v : s.Move t F)

def Unital (x : C) : Prop :=
  (v.app x _).hom ≫ₐ F.map (s.unit x).hom = (t.unit _).hom

variable {G : AF C E} {H : AF D E}
  (l : s.ModData u G) (r : t.ModData u H)
  (σ : AT (F.seq H) G)

def Agree (x : C) (a : A) : Prop :=
  (r.move _ a).hom ≫ₐ H.map (v.app x a).hom ≫ₐ σ.app _ =
    u.map (σ.app x) (aid a) ≫ₐ (l.move _ _).hom

lemma agree_unit {x} (h : Unital v x) : Agree v l r σ x (tUnit A) := by
  have n := σ.natural (s.unit x).hom
  change H.map (F.map _) ≫ₐ _ = _ at n
  apply (G.map_isIso (s.unit x).hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← n, ← raₐ% AF.map_seq]
  unfold Unital at h
  rw [h, raₐ% r.unit, Mor.seq_assoc, l.unit, u.unit_nat]
  rfl

section
variable {v l r σ}
/-- Iso of input objects is harmless. -/
lemma Agree.iso {x y} {a} (h : Agree v l r σ x a) (i : IsoA x y) :
    Agree v l r σ y a := by
  unfold Agree at *
  have m : t.map (F.map i.hom) (aid a) ≫ₐ (v.app y a).hom =
    (v.app x a).hom ≫ₐ F.map (s.map i.hom (aid a)) := v.natural i.hom (aid a)
  have n := σ.natural (s.map i.hom (aid a))
  have e := σ.natural i.hom
  change H.map (F.map _) ≫ₐ _ = _ at n e
  have p : (u.map (H.map (F.map i.hom)) (aid a)).IsIso :=
    (u.right a).map_isIso (H.map_isIso (F.map_isIso i.hom_isIso))
  apply p.cancel_left.mp
  rw [raₐ% r.natural, ← raₐ% AF.map_seq, m, raₐ% AF.map_seq,n,
    ← Mor.seq_assoc _ (σ.app _), ← Mor.seq_assoc,h,
    Mor.seq_assoc, ← l.natural, ← raₐ% u.map_seq,
    ← raₐ% u.map_seq,e]
end

omit [Tensor A] in
private lemma flip {X Y P Q : E} (i : IsoA X P) (j : IsoA Y Q)
    (f : Mor X Y) (g : Mor P Q) :
    (i.hom ≫ₐ g = f ≫ₐ j.hom) ↔ g ≫ₐ j.inv = i.inv ≫ₐ f :=
  calc
    _ ↔ (i.hom ≫ₐ g) ≫ₐ j.inv = (f ≫ₐ j.hom) ≫ₐ j.inv :=
      j.inv_isIso.cancel_right.symm
    _ ↔ i.hom ≫ₐ g ≫ₐ j.inv = i.hom ≫ₐ i.inv ≫ₐ f := by
      rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid,
        raₐ% IsoA.hom_inv]
    _ ↔ _ := i.hom_isIso.cancel_left

/-- Test at an object identified via φ with the image. -/
lemma agree_test {x y} {a} (φ : IsoA (F x) y)
    (g : Mor (t y a) (F (s x a)))
    (k : (v.app x a).hom = t.map φ.hom (aid a) ≫ₐ g) :
    Agree v l r σ x a ↔
      (H.map g ≫ₐ σ.app _) ≫ₐ (l.move x a).inv =
        (r.move y a).inv ≫ₐ u.map (H.map φ.inv ≫ₐ σ.app x) (aid a) := by
  rw [← flip]
  have w : (u.map (H.map φ.inv) (aid a)).IsIso :=
    (u.right a).map_isIso (H.map_isIso φ.inv_isIso)
  unfold Agree
  rw [← w.cancel_left, raₐ% r.natural, ← raₐ% AF.map_seq,
    k, ← raₐ% t.map_seq, IsoA.inv_hom, Mor.aid_seq,t.map_aid,Mor.aid_seq,
    ← raₐ% u.map_seq, Mor.aid_seq]

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
