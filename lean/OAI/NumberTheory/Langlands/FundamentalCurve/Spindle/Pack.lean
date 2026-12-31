module

public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Column packing in additive categories

This wrapper around the BiproData API lets us work with actual diagrams on
objects given as biproducts of copies. We emphasize the maps (projections,
inclusions) over any specific syntax.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

variable {C D : Ac} {X A B : C} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Coordinate data presenting A as ι copies of X. -/
structure Pack (X A : C) (ι : Type) [Fintype ι] where
  inc : ι → Mor X A
  proj : ι → Mor A X
  diag (i) : inc i ≫ₐ proj i = aid X
  off {i j} : i ≠ j → inc i ≫ₐ proj j = 0
  total : ∑ i, proj i ≫ₐ inc i = aid A

namespace Pack

def biproPack (X : C) (ι : Type) [Fintype ι] : Pack X (bipro fun _ : ι => X) ι where
  inc := bipro.incl _
  proj := bipro.proj _
  diag := bipro.incl_proj _
  off := bipro.incl_proj_ne _
  total := bipro.total _

def zero (X : C) : Pack X (0 : C) Empty where
  inc := Empty.elim
  proj := Empty.elim
  diag i := Empty.elim i
  off {i} := Empty.elim i
  total := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ((IsZeroA.zero C).eq_from _).symm

def one (X : C) : Pack X X Unit where
  inc _ := aid X
  proj _ := aid X
  diag _ := by simp
  off h := absurd (Subsingleton.elim ..) h
  total := by rw [Finset.univ_unique, Finset.sum_singleton, Mor.seq_aid]

variable (p : Pack X A ι)

def re (e : κ ≃ ι) : Pack X A κ where
  inc i := p.inc (e i)
  proj i := p.proj (e i)
  diag _ := p.diag _
  off h := p.off (e.injective.ne h)
  total := (e.sum_comp _).trans p.total

def plus (q : Pack X B κ) : Pack X (bip A B) (ι ⊕ κ) where
  inc
  | .inl i => p.inc i ≫ₐ bip.inl
  | .inr j => q.inc j ≫ₐ bip.inr
  proj
  | .inl i => bip.fst ≫ₐ p.proj i
  | .inr j => bip.snd ≫ₐ q.proj j
  diag := by rintro (_|_) <;> simp [diag]
  off := by
    rintro (i|i) (j|j) <;> simp
    exact p.off
    exact q.off
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Mor.seq_assoc, ← Mor.seq_sum]
    simp only [← Mor.seq_assoc, ← Mor.sum_seq, p.total, q.total, Mor.seq_aid]
    exact bip.total _ _

def af (F : AF C D) : Pack (F X) (F A) ι where
  inc i := F.map (p.inc i)
  proj i := F.map (p.proj i)
  diag i := by rw [← F.map_seq, diag, F.map_aid]
  off h := by rw [← F.map_seq, off p h, F.map_zero]
  total := by simp only [← F.map_seq, ← F.map_sum, total, F.map_aid]

/-- Compose presentations (new column composed of copies of old column). -/
def join (q : Pack A B κ) : Pack X B (ι × κ) where
  inc ij := p.inc ij.1 ≫ₐ q.inc ij.2
  proj ij := q.proj ij.2 ≫ₐ p.proj ij.1
  diag i := by rw [Mor.seq_assoc, ← Mor.seq_assoc (q.inc _), diag, Mor.aid_seq, diag]
  off {i j} h := by
    rw [Mor.seq_assoc, ← Mor.seq_assoc (q.inc _)]
    by_cases e : i.2 = j.2
    · rw [e, diag, Mor.aid_seq, p.off (fun e' => h (Prod.ext e' e))]
    · rw [q.off e, Mor.zero_seq, Mor.seq_zero]
  total := by
    rw [Fintype.sum_prod_type_right]
    simp only [Mor.seq_assoc, ← Mor.seq_sum]
    simp only [← Mor.seq_assoc, ← Mor.sum_seq, p.total, Mor.seq_aid]
    exact q.total

theorem ext_out {f g : Mor A B} (h : ∀ i, p.inc i ≫ₐ f = p.inc i ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← p.total, Mor.sum_seq, Mor.sum_seq]
  exact Finset.sum_congr rfl fun i _ => by rw [Mor.seq_assoc, Mor.seq_assoc, h]

theorem ext_in {f g : Mor B A} (h : ∀ i, f ≫ₐ p.proj i = g ≫ₐ p.proj i) : f = g := by
  rw [← Mor.seq_aid f, ← Mor.seq_aid g, ← p.total, Mor.seq_sum, Mor.seq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Mor.seq_assoc, h, Mor.seq_assoc]

attribute [simp] diag total

def desc (f : ι → Mor X B) : Mor A B := ∑ i, p.proj i ≫ₐ f i
def lift (f : ι → Mor B X) : Mor B A := ∑ i, f i ≫ₐ p.inc i

@[simp] theorem inc_desc (f : ι → Mor X B) (i : ι) : p.inc i ≫ₐ p.desc f = f i := by
  rw [desc, Mor.seq_sum, Finset.sum_eq_single i]
  · rw [← Mor.seq_assoc, diag, Mor.aid_seq]
  · intro j _ h
    rw [← Mor.seq_assoc, p.off h.symm, Mor.zero_seq]
  · simp

@[simp] theorem lift_proj (f : ι → Mor B X) (i : ι) : p.lift f ≫ₐ p.proj i = f i := by
  rw [lift, Mor.sum_seq, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Mor.seq_assoc, p.off h, Mor.seq_zero]
  · simp

def map {Y : C} (q : Pack Y B ι) (f : Mor X Y) : Mor A B :=
  p.desc fun i => f ≫ₐ q.inc i

@[simp] theorem inc_map {Y : C} (q : Pack Y B ι) (f : Mor X Y) (i : ι) :
    p.inc i ≫ₐ p.map q f = f ≫ₐ q.inc i := inc_desc ..

@[simp] theorem map_proj {Y : C} (q : Pack Y B ι) (f : Mor X Y) (j : ι) :
    p.map q f ≫ₐ q.proj j = p.proj j ≫ₐ f := by
  apply p.ext_out
  intro i
  rw [← Mor.seq_assoc, inc_map, Mor.seq_assoc, ← Mor.seq_assoc (p.inc i)]
  by_cases h : i = j
  · subst j; simp
  · simp [p.off h, q.off h]

@[simp] theorem map_id : p.map p (aid X) = aid A := p.ext_out (by simp)

@[simp] theorem map_seq {Y Z E : C} (q : Pack Y B ι) (r : Pack Z E ι)
    (f : Mor X Y) (g : Mor Y Z) :
    p.map q f ≫ₐ q.map r g = p.map r (f ≫ₐ g) := by
  apply r.ext_in
  intro i
  rw [Mor.seq_assoc, map_proj, ← Mor.seq_assoc, map_proj, map_proj, Mor.seq_assoc]

def iso {Y : C} (q : Pack Y B ι) (e : IsoA X Y) : IsoA A B where
  hom := p.map q e.hom
  inv := q.map p e.inv
  hom_inv := by simp
  inv_hom := by simp

end Pack
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
