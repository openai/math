module

public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Cable, literal biproduct data with a specified output object
Like BiproData with specified object, and using Fintype.
For combining seams at different levels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {C D : Ac.{0}} {I J : Type} [Fintype I] [Fintype J]
variable {X Y : I → C} {x y z : C}

structure Cable (X : I → C) (x : C) where
  incl : ∀ i, Mor (X i) x
  proj : ∀ i, Mor x (X i)
  diag (i) : incl i ≫ₐ proj i = aid _
  off {i j} : i ≠ j → incl i ≫ₐ proj j = 0
  total : (∑ i, proj i ≫ₐ incl i) = aid _

namespace Cable

variable (a : Cable X x) (b : Cable Y y)

theorem ext_out {f g : Mor x y} (h : ∀ i, a.incl i ≫ₐ f = a.incl i ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← a.total]
  simp only [Mor.sum_seq, Mor.seq_assoc, h]

theorem ext_in {f g : Mor y x} (h : ∀ i, f ≫ₐ a.proj i = g ≫ₐ a.proj i) : f = g := by
  rw [← Mor.seq_aid f, ← Mor.seq_aid g, ← a.total]
  simp only [Mor.seq_sum, ← Mor.seq_assoc, h]

theorem proj_iff (f : ∀ i, Mor (X i) (Y i)) (g : Mor x y) :
    (∀ i, g ≫ₐ b.proj i = a.proj i ≫ₐ f i) ↔
    (∀ i, a.incl i ≫ₐ g = f i ≫ₐ b.incl i) := by
  constructor
  · intro h i
    apply b.ext_in
    intro j
    rw [Mor.seq_assoc, Mor.seq_assoc, h, ← Mor.seq_assoc]
    obtain rfl|ne := eq_or_ne i j
    · rw [a.diag, b.diag, Mor.aid_seq, Mor.seq_aid]
    · rw [a.off ne, b.off ne, Mor.zero_seq, Mor.seq_zero]
  · intro h j
    apply a.ext_out
    intro i
    rw [← Mor.seq_assoc, ← Mor.seq_assoc, h, Mor.seq_assoc]
    obtain rfl|ne := eq_or_ne i j
    · rw [a.diag, b.diag, Mor.aid_seq, Mor.seq_aid]
    · rw [a.off ne, b.off ne, Mor.zero_seq, Mor.seq_zero]

@[instance_reducible]
def bp (X : I → C) : Cable X (bipro X) where
  incl := bipro.incl X
  proj := bipro.proj X
  diag := by simp
  off h := bipro.incl_proj_ne _ h
  total := bipro.total _

def compare (b : Cable X y) : Mor x y :=
  ∑ i, a.proj i ≫ₐ b.incl i

@[simp] theorem incl_compare (b : Cable X y) (i) : a.incl i ≫ₐ a.compare b = b.incl i := by
  rw [compare, Mor.seq_sum, Finset.sum_eq_single i, ← Mor.seq_assoc, diag, Mor.aid_seq]
  · intro j _ h; rw [← Mor.seq_assoc, a.off h.symm, Mor.zero_seq]
  · simp

@[simp] theorem compare_proj (b : Cable X y) (i) : a.compare b ≫ₐ b.proj i = a.proj i := by
  rw [compare, Mor.sum_seq, Finset.sum_eq_single i, Mor.seq_assoc, diag, Mor.seq_aid]
  · intro j _ h; rw [Mor.seq_assoc, b.off h, Mor.seq_zero]
  · simp

def iso (b : Cable X y) : IsoA x y where
  hom := a.compare b
  inv := b.compare a
  hom_inv := a.ext_in fun i => by simp
  inv_hom := b.ext_in fun i => by simp

def frame : IsoA (bipro X) x :=
  (bp _).iso a

theorem frame_incl (i) : bipro.incl X i ≫ₐ a.frame.hom = a.incl i :=
  (bp X).incl_compare _ _

theorem frame_proj (i) : a.frame.hom ≫ₐ a.proj i = bipro.proj X i :=
  (bp X).compare_proj _ _

theorem arrow_iff (f : ∀ i, Mor (X i) (Y i)) (g : Mor x y) :
    (a.frame.inv ≫ₐ bipro.map f ≫ₐ b.frame.hom) = g ↔
    (∀ i, a.incl i ≫ₐ g = f i ≫ₐ b.incl i) := by
  have h (i) :
      a.incl i ≫ₐ a.frame.inv ≫ₐ bipro.map f ≫ₐ b.frame.hom = f i ≫ₐ b.incl i := by
    rw [← frame_incl, Mor.seq_assoc, ← Mor.seq_assoc a.frame.hom, IsoA.hom_inv,
      Mor.aid_seq, ← Mor.seq_assoc, bipro.incl_map, Mor.seq_assoc, frame_incl]
  exact ⟨by rintro rfl; exact h, fun e => a.ext_out fun i => (h i).trans (e i).symm⟩

def map (F : AF C D) : Cable (fun i => F (X i)) (F x) where
  incl i := F.map (a.incl i)
  proj i := F.map (a.proj i)
  diag i := by rw [← F.map_seq, diag, F.map_aid]
  off h := by rw [← F.map_seq, a.off h, F.map_zero]
  total := by simp only [← F.map_seq, ← F.map_sum, total, F.map_aid]

def reindex (e : J ≃ I) : Cable (fun i => X (e i)) x where
  incl i := a.incl (e i)
  proj i := a.proj (e i)
  diag _ := a.diag _
  off h := a.off (e.injective.ne h)
  total := (e.sum_comp fun i => a.proj i ≫ₐ a.incl i).trans a.total

def via {W : I → C} (e : ∀ i, IsoA (W i) (X i)) : Cable W x where
  incl i := (e i).hom ≫ₐ a.incl i
  proj i := a.proj i ≫ₐ (e i).inv
  diag i := by rw [Mor.seq_assoc, ← Mor.seq_assoc (a.incl _), diag]; simp
  off h := by rw [Mor.seq_assoc, ← Mor.seq_assoc (a.incl _), a.off h]; simp
  total := by simpa using a.total

def out (e : IsoA x y) : Cable X y where
  incl i := a.incl i ≫ₐ e.hom
  proj i := e.inv ≫ₐ a.proj i
  diag i := by simp [diag]
  off h := by simp [a.off h]
  total := by
    simp only [Mor.seq_assoc e.inv, ← Mor.seq_sum, ← Mor.seq_assoc (a.proj _),
      ← Mor.sum_seq, total]
    simp

def prod {W : I × J → C} (c : ∀ i, Cable (fun j => W (i,j)) (X i)) : Cable W x where
  incl k := (c k.1).incl k.2 ≫ₐ a.incl k.1
  proj k := a.proj k.1 ≫ₐ (c k.1).proj k.2
  diag k := by rw [Mor.seq_assoc, ← Mor.seq_assoc (a.incl _), diag, Mor.aid_seq, diag]
  off := by
    rintro ⟨i,j⟩ ⟨t,u⟩ h
    dsimp only
    rw [Mor.seq_assoc, ← Mor.seq_assoc (a.incl _)]
    obtain rfl|ne := eq_or_ne i t
    · rw [diag, Mor.aid_seq, off]
      exact fun e => h (Prod.ext rfl e)
    · rw [a.off ne]; simp
  total := by
    rw [Fintype.sum_prod_type, ← a.total]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Mor.seq_assoc (a.proj _), ← Mor.seq_assoc ((c i).proj _), ← Mor.seq_sum,
      ← Mor.sum_seq, total, Mor.aid_seq]

end Cable

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
