module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Block decompositions for active arrows. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

variable {B : Bench} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A decomposition of X. Like BiproData, but on predetermined wires. -/
structure Slots (A : ι → B.N) (X : B.N) where
  incl : ∀ i, B.Arr (A i) X
  proj : ∀ i, B.Arr X (A i)
  same : ∀ i, incl i ≫ₐ proj i = aid _
  off : ∀ {i j}, i ≠ j → incl i ≫ₐ proj j = 0
  total : ∑ i, proj i ≫ₐ incl i = aid _

namespace Slots

def std (A : ι → B.N) : Slots A (bipro A) where
  incl i := B.F.map (bipro.incl A i)
  proj i := B.F.map (bipro.proj A i)
  same i := by rw [← AF.map_seq, bipro.incl_proj, AF.map_aid]
  off h := by rw [← AF.map_seq, bipro.incl_proj_ne _ h, AF.map_zero]
  total := by simp only [← AF.map_seq, ← AF.map_sum, bipro.total, AF.map_aid]

variable {A : ι → B.N} {X Y : B.N} (x : Slots A X)

def reindex (e : κ ≃ ι) : Slots (fun j => A (e j)) X where
  incl j := x.incl (e j)
  proj j := x.proj (e j)
  same j := x.same (e j)
  off h := x.off (e.injective.ne h)
  total := (e.sum_comp _).trans x.total

def wr (D : B.N) : Slots (fun i => A i ⊗ₒ D) (X ⊗ₒ D) where
  incl i := B.A.wr (x.incl i) D
  proj i := B.A.wr (x.proj i) D
  same i := by rw [← Active.wr_seq, x.same, Active.wr_aid]
  off h := by rw [← Active.wr_seq, x.off h, Active.wr_zero]
  total := by
    simp only [← Active.wr_seq]
    rw [← Active.wr_aid B.A, ← x.total]
    exact (map_sum (B.A.wrHom _ _ _) _ _).symm

def wl (D : B.N) : Slots (fun i => D ⊗ₒ A i) (D ⊗ₒ X) where
  incl i := B.A.wl D (x.incl i)
  proj i := B.A.wl D (x.proj i)
  same i := by rw [← Active.wl_seq, x.same, Active.wl_aid]
  off h := by rw [← Active.wl_seq, x.off h, Active.wl_zero]
  total := by
    simp only [← Active.wl_seq]
    rw [← Active.wl_aid B.A, ← x.total]
    exact (map_sum (B.A.wlHom _ _ _) _ _).symm

def data : BiproData (fun i => B.F (A i)) where
  obj := B.F X
  incl := x.incl
  proj := x.proj
  diag := x.same
  off := x.off
  ext_out {_ f g} h := by
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← x.total]
    simp only [Mor.sum_seq, Mor.seq_assoc, h]

theorem out {f g : B.Arr X Y} (h : ∀ i, x.incl i ≫ₐ f = x.incl i ≫ₐ g) : f = g :=
  x.data.ext_out h

theorem into {f g : B.Arr Y X} (h : ∀ i, f ≫ₐ x.proj i = g ≫ₐ x.proj i) : f = g :=
  x.data.ext_in h

def row (f : ∀ i, B.Arr (A i) Y) : B.Arr X Y :=
  ∑ i, x.proj i ≫ₐ f i

def col (f : ∀ i, B.Arr Y (A i)) : B.Arr Y X :=
  ∑ i, f i ≫ₐ x.incl i

theorem incl_row (f : ∀ i, B.Arr (A i) Y) (i : ι) :
    x.incl i ≫ₐ x.row f = f i := by
  rw [row, Mor.seq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), raₐ% x.same]
  intro j _ h
  rw [raₐ% x.off h.symm, Mor.zero_seq]

theorem col_proj (f : ∀ i, B.Arr Y (A i)) (i : ι) :
    x.col f ≫ₐ x.proj i = f i := by
  rw [col, Mor.sum_seq, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Mor.seq_assoc, x.same, Mor.seq_aid]
  intro j _ h
  rw [Mor.seq_assoc, x.off h, Mor.seq_zero]

section

variable {C : κ → B.N} (y : Slots C Y)

def entry (f : B.Arr X Y) (i : ι) (j : κ) : B.Arr (A i) (C j) :=
  x.incl i ≫ₐ f ≫ₐ y.proj j

theorem entry_wr (f : B.Arr X Y) (D : B.N) (i : ι) (j : κ) :
    (x.wr D).entry (y.wr D) (B.A.wr f D) i j = B.A.wr (x.entry y f i j) D := by
  rw [entry, entry, Active.wr_seq, Active.wr_seq]
  rfl

theorem entry_wl (D : B.N) (f : B.Arr X Y) (i : ι) (j : κ) :
    (x.wl D).entry (y.wl D) (B.A.wl D f) i j = B.A.wl D (x.entry y f i j) := by
  rw [entry, entry, Active.wl_seq, Active.wl_seq]
  rfl

theorem entry_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    (e : ι' ≃ ι) (d : κ' ≃ κ) (f : B.Arr X Y) (i : ι') (j : κ') :
    (x.reindex e).entry (y.reindex d) f i j = x.entry y f (e i) (d j) := rfl

end

section

variable {C : ι → B.N} (y : Slots C Y)

def diag (f : ∀ i, B.Arr (A i) (C i)) : B.Arr X Y :=
  x.row fun i => f i ≫ₐ y.incl i

theorem incl_diag (f : ∀ i, B.Arr (A i) (C i)) (i : ι) :
    x.incl i ≫ₐ x.diag y f = f i ≫ₐ y.incl i :=
  x.incl_row _ _

theorem diag_proj (f : ∀ i, B.Arr (A i) (C i)) (i : ι) :
    x.diag y f ≫ₐ y.proj i = x.proj i ≫ₐ f i := by
  apply x.out
  intro j
  rw [raₐ% x.incl_diag]
  by_cases h : j = i
  · subst j
    rw [y.same, raₐ% x.same, Mor.seq_aid]
  · rw [y.off h, raₐ% x.off h, Mor.seq_zero, Mor.zero_seq]

def iso (u : ∀ i, IsoA (B.F (A i)) (B.F (C i))) : IsoA (B.F X) (B.F Y) where
  hom := x.diag y fun i => (u i).hom
  inv := y.diag x fun i => (u i).inv
  hom_inv := x.out fun i => by
    rw [raₐ% x.incl_diag, y.incl_diag, raₐ% (u i).hom_inv, Mor.seq_aid]
  inv_hom := y.out fun i => by
    rw [raₐ% y.incl_diag, x.incl_diag, raₐ% (u i).inv_hom, Mor.seq_aid]

include x y in
theorem rank_match (u : ∀ i, IsoA (B.F (A i)) (B.F (C i))) :
    B.rank X = B.rank Y :=
  B.rank_eq (x.iso y u)

end

variable {A' : ι → B.N} {C C' : κ → B.N} {X' Y' : B.N}
  (y : Slots C Y) (x' : Slots A' X') (y' : Slots C' Y')

/-- Assemble an entrywise commuting square. -/
theorem square (f : B.Arr X Y) (g : B.Arr X' Y')
    (u : ∀ i, B.Arr (A i) (A' i)) (v : ∀ j, B.Arr (C j) (C' j))
    (h : ∀ i j, x.entry y f i j ≫ₐ v j = u i ≫ₐ x'.entry y' g i j) :
    f ≫ₐ y.diag y' v = x.diag x' u ≫ₐ g := by
  apply x.out
  intro i
  apply y'.into
  intro j
  simp only [Mor.seq_assoc]
  rw [y.diag_proj, raₐ% x.incl_diag]
  simpa only [entry, Mor.seq_assoc] using h i j

end Slots
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
