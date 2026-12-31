module

public import OAI.NumberTheory.Langlands.ActionA.ModData.Zipped
public import OAI.NumberTheory.Langlands.Active.EscortActive

/-!
# A scalar through an action

Module comparison at a detector. Send a passive actor arrow in a
pair of possibly active frames. The result is sensed on an untwisted
row as the action of the corresponding active scalar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Clang

open scoped Ac

variable {A D C : Ac} [Tensor A]
  {F : AF A C} {S : ActionA D A} {T : ActionA C A} {o : AF D C}
  (p : S.ModData T o) (z : (ActionA.regular A).ModData T F)
  {X : A} {x : D} (i : Mor (o x) (F X)) {a b c : A}

/-- Test after acting. -/
def port (a : A) : Mor (o (S x a)) (F (X ⊗ₒ a)) :=
  (p.move _ _).inv ≫ₐ T.map i (aid a) ≫ₐ (z.zip _ _).hom

def Senses (f : Mor (S x a) (S x b)) (g : Mor (F a) (F b)) : Prop :=
  o.map f ≫ₐ port p z i b = port p z i a ≫ₐ z.active.wl X g

theorem senses_map (g : Mor a b) :
    Senses p z i (S.map (aid x) g) (F.map g) := by
  unfold Senses port
  apply (p.move x a).hom_isIso.cancel_left.mp
  rw [← raₐ% p.natural, o.map_aid, raₐ% IsoA.hom_inv]
  simp only [Mor.seq_assoc]
  rw [raₐ% IsoA.hom_inv, z.active.wl_passive, z.zip_left]
  rw [← Mor.seq_assoc, ← T.map_seq, ← Mor.seq_assoc, ← T.map_seq,
      Mor.aid_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq]

theorem port_unit :
    port p z i (tUnit A) ≫ₐ F.map (tRUnit X).hom =
      o.map (S.unit x).hom ≫ₐ i := by
  apply (p.move x _).hom_isIso.cancel_left.mp
  rw [raₐ% p.unit, port, Mor.seq_assoc, raₐ% IsoA.hom_inv, Mor.seq_assoc,
    z.zip_unit, T.unit_nat]

variable {p z i}

theorem Senses.seq {f g f' g'}
    (h : Senses p z i (a := a) (b := b) f g)
    (k : Senses p z i (b := c) f' g') :
    Senses p z i (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Senses, o.map_seq, Mor.seq_assoc, z.active.wl_seq]
  unfold Senses at h k
  rw [k, raₐ% h]

theorem Senses.inv {f : IsoA (S x a) (S x b)} {g : IsoA (F a) (F b)}
    (h : Senses p z i f.hom g.hom) :
    Senses p z i f.inv g.inv := by
  unfold Senses at *
  apply (o.map_isIso f.hom_isIso).cancel_left.mp
  rw [raₐ% h, ← Mor.seq_assoc, ← o.map_seq, ← z.active.wl_seq, IsoA.hom_inv,
    IsoA.hom_inv, o.map_aid, z.active.wl_aid, Mor.aid_seq, Mor.seq_aid]

theorem Senses.impulse {f : Mor (S x (tUnit A)) (S x (tUnit A))} {g}
    (h : Senses p z i f g) :
    o.map ((S.unit x).inv ≫ₐ f ≫ₐ (S.unit x).hom) ≫ₐ i =
      i ≫ₐ z.active.impulse g X := by
  unfold Senses at h
  apply (o.map_isIso (S.unit x).hom_isIso).cancel_left.mp
  rw [← raₐ% o.map_seq, raₐ% IsoA.hom_inv, o.map_seq, Mor.seq_assoc,
      ← port_unit p z, raₐ% h]
  rw [← Mor.seq_assoc _ i, ← port_unit p z, Mor.seq_assoc, z.active.impulse_in]

variable (p z i)

theorem senses_pair (u v : IsoA (S x (tUnit A)) (S x a)) (g : Mor a a)
    {r t : IsoA (F (tUnit A)) (F a)}
    (h : Senses p z i u.hom r.hom) (k : Senses p z i v.hom t.hom) :
    o.map (((S.unit x).inv ≫ₐ u.hom) ≫ₐ S.map (aid x) g ≫ₐ
        (v.inv ≫ₐ (S.unit x).hom)) ≫ₐ i =
      i ≫ₐ z.active.impulse (r.hom ≫ₐ F.map g ≫ₐ t.inv) X := by
  simpa only [Mor.seq_assoc] using (h.seq ((senses_map p z i g).seq k.inv)).impulse

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Clang
