module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper





/-!
Rebracket y*p into x*(m*p), where x=(s,t), y=(s,t*m).
-/

namespace Rebracket

variable {I : Type} {M : Machine I}
variable (s t m p : Batch M.N)

abbrev L := (s.mul (t.mul m)).mul p
abbrev R := (s.mul t).mul (m.mul p)

def hom : MX M (L s t m p) (R s t m p) :=
  (Rib.assoc _ _ _).hom.seq (((Rib.assoc _ _ _).hom.wl s).seq (Rib.assoc _ _ _).inv)

def inv : MX M (R s t m p) (L s t m p) :=
  (Rib.assoc _ _ _).hom.seq (((Rib.assoc _ _ _).inv.wl s).seq (Rib.assoc _ _ _).inv)

lemma cancel {x y z} (d : Rib (N := M.N) x y) (g : MX M _ z) :
    (d.hom.wl s).seq ((d.inv.wl s).seq g) = g := by
  rw [← MX.assoc,← MX.wl_seq,Rib.hom_inv,MX.wl_id,MX.id_seq]

lemma cancel' {x y z} (d : Rib (N := M.N) x y) (g : MX M _ z) :
    (d.inv.wl s).seq ((d.hom.wl s).seq g) = g := by
  rw [← MX.assoc,← MX.wl_seq,Rib.inv_hom,MX.wl_id,MX.id_seq]

lemma hom_inv : (hom s t m p).seq (inv s t m p) = MX.id _ _ := by simp [hom,inv,cancel]

lemma inv_hom : (inv s t m p).seq (hom s t m p) = MX.id _ _ := by simp [hom,inv,cancel']


variable {U} {G : Guard M}

lemma guard (h : G.Good U) :
    G.OK U (hom s t m p) ∧ G.OK U (inv s t m p) := by
  have a := Rib.guarded_assoc h s (t.mul m) p
  have b := Rib.guarded_assoc h t m p
  have c := Rib.guarded_assoc h s t (m.mul p)
  exact ⟨(a.hom h).seq h (((b.hom h).wl h _).seq h (c.inv h)),
    (c.hom h).seq h (((b.inv h).wl h _).seq h (a.inv h))⟩

lemma inv_right {q} (f : MX M p q) :
    (Rib.assoc s t _).inv.seq (f.wl (s.mul t)) =
      ((f.wl t).wl s).seq (Rib.assoc _ _ _).inv := by
  rw [← MX.seq_id (f.wl _), ← Rib.hom_inv (Rib.assoc s t q), ← MX.assoc (f.wl _),
      ← Rib.assoc_right,MX.assoc,Rib.inv_hom_seq]

lemma natural {q} (f : MX M p q) :
    (hom s t m p).seq ((f.wl m).wl (s.mul t)) =
      (f.wl (s.mul (t.mul m))).seq (hom s t m q) := by
  rw [hom,MX.assoc,MX.assoc,inv_right, ← MX.assoc ((MX.wl s _)), ← MX.wl_seq,
    Rib.assoc_right, MX.wl_seq,MX.assoc,← MX.assoc,Rib.assoc_right,MX.assoc]
  rfl

end Rebracket

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
