module

public import OAI.NumberTheory.Langlands.PPDefs
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.ModularLattice
import OAI.NumberTheory.Langlands.CutsModel

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP

open scoped Ac

variable {C : Ac} (S : PP C) {X Y Z : C}

theorem gc (f : Mor X Y) : GaloisConnection (S.map f) (S.pre f) := by
  intro p q
  simp [pp_chase]

theorem map_le_iff {f : Mor X Y} {p q} : S.map f p ≤ q ↔ p ≤ S.pre f q :=
  S.gc f _ _

theorem le_pre_map (f : Mor X Y) (p) : p ≤ S.pre f (S.map f p) :=
  (S.gc f).le_u_l p

theorem map_pre_le (f : Mor X Y) (q) : S.map f (S.pre f q) ≤ q :=
  (S.gc f).l_u_le q

theorem map_mono (f : Mor X Y) : Monotone (S.map f) := (S.gc f).monotone_l

theorem pre_mono (f : Mor X Y) : Monotone (S.pre f) := (S.gc f).monotone_u

@[simp] theorem map_bot (f : Mor X Y) : S.map f ⊥ = ⊥ := (S.gc f).l_bot

@[simp] theorem pre_top (f : Mor X Y) : S.pre f ⊤ = ⊤ := (S.gc f).u_top

theorem map_sup (f : Mor X Y) (p q) : S.map f (p ⊔ q) = S.map f p ⊔ S.map f q :=
  (S.gc f).l_sup

theorem pre_inf (f : Mor X Y) (p q) : S.pre f (p ⊓ q) = S.pre f p ⊓ S.pre f q :=
  (S.gc f).u_inf

@[simp] theorem map_aid (p : S.pred X) : S.map (aid X) p = p := by simp [pp_chase]

@[simp] theorem pre_aid (p : S.pred X) : S.pre (aid X) p = p := by simp [pp_chase]

theorem map_seq (f : Mor X Y) (g : Mor Y Z) (p) :
    S.map (f ≫ₐ g) p = S.map g (S.map f p) := by simp [pp_chase]

theorem pre_seq (f : Mor X Y) (g : Mor Y Z) (q) :
    S.pre (f ≫ₐ g) q = S.pre f (S.pre g q) := by simp [pp_chase]

@[simp] theorem pre_zero (q) : S.pre (0 : Mor X Y) q = ⊤ := by simp [pp_chase]

@[simp] theorem map_zero (p) : S.map (0 : Mor X Y) p = ⊥ :=
  bot_unique (S.map_le_iff.mpr (by simp))

@[simp] theorem pre_neg (f : Mor X Y) (q) : S.pre (-f) q = S.pre f q := by simp [pp_chase]

@[simp] theorem map_neg (f : Mor X Y) (p) : S.map (-f) p = S.map f p :=
  eq_of_forall_ge_iff fun _ => by rw [map_le_iff, map_le_iff, pre_neg]

theorem map_add_le (f g : Mor X Y) (p) : S.map (f + g) p ≤ S.map f p ⊔ S.map g p := by
  rw [map_le_iff]
  simp only [pp_chase]
  exact fun x h => ⟨_, _, ⟨_, h, rfl⟩, ⟨_, h, rfl⟩, rfl⟩

theorem map_inf_pre (f : Mor X Y) (p q) :
    S.map f (p ⊓ S.pre f q) = S.map f p ⊓ q := by
  simp only [pp_chase]
  grind

theorem le_pre_add (f g : Mor X Y) (q) :
    S.pre f q ⊓ S.pre g q ≤ S.pre (f + g) q := by
  simp only [pp_chase]
  exact fun _ h => S.model.add_mem h.1 h.2

theorem pre_sup_map (f : Mor X Y) (q p) :
    S.pre f (q ⊔ S.map f p) = S.pre f q ⊔ p := by
  simp only [pp_chase]
  intro x
  constructor
  · rintro ⟨y, _, hy, ⟨z, hz, rfl⟩, he⟩
    exact ⟨x - z, z, by simpa [← he], hz, sub_add_cancel _ _⟩
  · rintro ⟨_, _, hy, hz, rfl⟩
    exact ⟨_, _, hy, ⟨_, hz, rfl⟩, (map_add ..).symm⟩

theorem map_pre (f : Mor X Y) (q) :
    S.map f (S.pre f q) = S.map f ⊤ ⊓ q := by
  simpa using S.map_inf_pre f ⊤ q

theorem pre_map (f : Mor X Y) (p) :
    S.pre f (S.map f p) = S.pre f ⊥ ⊔ p := by
  simpa using S.pre_sup_map f ⊥ p

theorem pre_map_of_le {f : Mor X Y} {p} (h : S.pre f ⊥ ≤ p) :
    S.pre f (S.map f p) = p := by rw [pre_map, sup_eq_right.mpr h]

theorem map_pre_of_le {f : Mor X Y} {q} (h : q ≤ S.map f ⊤) :
    S.map f (S.pre f q) = q := by rw [map_pre, inf_eq_right.mpr h]

instance : IsModularLattice (S.pred X) where
  sup_inf_le_assoc_of_le {p} q {r} h := by
    simp only [pp_chase]
    rintro _ ⟨⟨x, y, hx, hy, rfl⟩, hz⟩
    exact ⟨_, _, hx, ⟨hy, by simpa using S.model.sub_mem hz (S.model.mono h hx)⟩, rfl⟩

instance : Subsingleton (S.pred 0) where
  allEq _ _ := by simp [pp_chase]

section Iso

variable (e : IsoA X Y)

@[simp] theorem map_inv_hom (p) : S.map e.inv (S.map e.hom p) = p := by
  rw [← map_seq, e.hom_inv, map_aid]

@[simp] theorem map_hom_inv (q) : S.map e.hom (S.map e.inv q) = q := by
  rw [← map_seq, e.inv_hom, map_aid]

@[simp] theorem pre_inv_hom (q) : S.pre e.inv (S.pre e.hom q) = q := by
  rw [← pre_seq, e.inv_hom, pre_aid]

@[simp] theorem pre_hom_inv (p) : S.pre e.hom (S.pre e.inv p) = p := by
  rw [← pre_seq, e.hom_inv, pre_aid]

theorem map_hom (p) : S.map e.hom p = S.pre e.inv p := by
  refine le_antisymm (S.map_le_iff.mpr (by simp)) ?_
  simpa using S.map_mono e.hom (S.map_pre_le e.inv p)

theorem map_inv (q) : S.map e.inv q = S.pre e.hom q := S.map_hom e.symm q

@[simp] theorem map_hom_le_iff {p q} :
    S.map e.hom p ≤ S.map e.hom q ↔ p ≤ q := by
  rw [map_le_iff, ← map_inv, map_inv_hom]

@[simp] theorem map_inv_le_iff {p q} :
    S.map e.inv p ≤ S.map e.inv q ↔ p ≤ q := S.map_hom_le_iff e.symm

@[simp] theorem map_hom_top : S.map e.hom ⊤ = ⊤ := by rw [map_hom, pre_top]

@[simp] theorem map_inv_top : S.map e.inv ⊤ = ⊤ := by rw [map_inv, pre_top]

@[simp] theorem pre_hom_bot : S.pre e.hom ⊥ = ⊥ := by rw [← map_inv, map_bot]

@[simp] theorem pre_inv_bot : S.pre e.inv ⊥ = ⊥ := by rw [← map_hom, map_bot]

/-- Transport by an isomorphism. -/
def iso : S.pred X ≃o S.pred Y where
  toFun := S.map e.hom
  invFun := S.map e.inv
  left_inv := S.map_inv_hom e
  right_inv := S.map_hom_inv e
  map_rel_iff' := S.map_hom_le_iff e

@[simp] theorem iso_apply (p) : S.iso e p = S.map e.hom p := rfl

@[simp] theorem iso_symm_apply (q) : (S.iso e).symm q = S.map e.inv q := rfl

end Iso

end OAI.NumberTheory.Langlands.PP
