module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Send

/-!
# Sector labels and transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Label

variable {A L : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
  {r : Label L A} {x : L}

def Splits.within (h : r.Splits x) : Label (Set.Iic x) A where
  cell := {
    toFun := fun s => ⟨x ⊓ r.cell s, (show _ ≤ x from inf_le_left)⟩
    map_sup' := fun a b => Subtype.ext (h.distrib a b)
    map_inf' := fun a b => Subtype.ext (show x ⊓ r.cell (a ∩ b) =
      x ⊓ r.cell a ⊓ (x ⊓ r.cell b) by rw [inf_inf_inf_comm,cell_inter,inf_idem])
    map_top' := Subtype.ext (show x ⊓ r.cell Set.univ = x by simp)
    map_bot' := Subtype.ext (show x ⊓ r.cell ∅ = ⊥ by simp)
  }

lemma within_val (h : r.Splits x) (s) : (h.within.cell s).val = x ⊓ r.cell s := rfl

lemma within_meet (h : r.Splits x) (s) (y : Set.Iic x) :
    (y ⊓ h.within.cell s).val = y.val ⊓ r.cell s := by
  change y.val ⊓ (x ⊓ _) = _
  rw [← inf_assoc, inf_eq_left.mpr y.property]

lemma within_split (h : r.Splits x) {y : Set.Iic x} (k : r.Splits y.val) :
    h.within.Splits y := by
  intro s
  apply Subtype.ext
  change (y ⊓ h.within.cell s).val ⊔ (y ⊓ h.within.cell sᶜ).val = y.val
  rw [within_meet,within_meet]
  exact k s

end Label

variable {t : Terrain} {D : Series t} {A : Type}

namespace Series.Matches

variable (m : D.Matches) (c : t.good → A)

def hub : Label m.ambient A where
  cell := {
    toFun := fun s => D.z.see fun i => sect (m.q i) (c ⁻¹' s)
    map_sup' := fun _ _ => congrArg D.z.see (funext fun _ => sect_union ..)
    map_inf' := fun _ _ => congrArg D.z.see (funext fun _ => sect_inter ..)
    map_top' := congrArg D.z.see (funext fun _ => sect_univ ..)
    map_bot' := congrArg D.z.see (funext fun _ => sect_empty ..)
  }

lemma hub_split (x) : (m.hub c).Splits x := by
  obtain ⟨y,rfl⟩ := D.z.exists_rep x
  intro s
  exact congrArg D.z.see (funext fun i => center (m.q i) (c ⁻¹' s) (y i))

end Series.Matches

namespace Apex

variable (a : Apex D) (m : D.Matches) (c : t.good → A)

def hub : Label (a.room m) A :=
  (m.hub_split c _).within

lemma hub_split (x) : (a.hub m c).Splits x :=
  Label.within_split _ (m.hub_split _ _)

lemma hub_atom_meet (x : a.room m) (u) :
    (x ⊓ (a.hub m c).atom u).val =
      x.val ⊓ D.z.see (fun i => sect (m.q i) (c ⁻¹' {u})) :=
  Label.within_meet (m.hub_split c _) _ _

end Apex

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
