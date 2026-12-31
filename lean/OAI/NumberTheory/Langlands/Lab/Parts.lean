module

public import OAI.NumberTheory.Langlands.EntropyLabels
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite product coordinates on a label

We don't assume the carrier of a product label is a Pi type. We use a
`Parts` presentation of it as a finite product: allowed functions jointly
bijective. When indexing is finite, this automatically has the universal
property of the product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Lab

variable {K : LabelKit} {ι : Type*}

/-- Product coordinates on a label. -/
@[ext]
structure Parts (L : Lab K) (A : ι → Lab K) where
  get : (i : ι) → L → A i
  isMap (i : ι) : L.IsMap (A i) (get i)
  bij : Function.Bijective (fun l i => get i l)

namespace Parts

variable {L : Lab K} {A : ι → Lab K} (p : Parts L A)

/-- Product coordinates as an equivalence. -/
def equiv : L ≃ ((i : ι) → A i) := Equiv.ofBijective _ p.bij

@[simp] lemma equiv_apply (l : L) (i : ι) : p.equiv l i = p.get i l := rfl

@[simp] lemma get_equiv_symm (i : ι) (a : ∀ i, A i) : p.get i (p.equiv.symm a) = a i :=
  congrFun (p.equiv.apply_symm_apply a) _

lemma eq_of_get_eq {l l' : L} (h : ∀ i, p.get i l = p.get i l') : l = l' :=
  p.bij.1 (funext h)


/-- Auxiliary right-associated product over a finite set of indices.
Also useful to construct product data by induction without transportation.
-/
inductive Build (A : ι → Lab K) [DecidableEq ι] :
    Finset ι → (L : Lab K) → ((∀ i, A i) → L) → Prop
  | nil : Build A ∅ K.unit (fun _ => ())
  | cons {s} {i : ι} {L : Lab K} {f : (∀ i, A i) → L} (hi : i ∉ s) (h : Build A s L f) :
      Build A (insert i s) ((A i).prod L) (fun x => (x i, f x))

namespace Build

variable [DecidableEq ι] {s : Finset ι} {f : (∀ i, A i) → L}

lemma exists_pack (A : ι → Lab K) (s : Finset ι) : ∃ L f, Build A s L f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, .nil⟩
  | @insert i s hi ih =>
    obtain ⟨_, _, h⟩ := ih
    exact ⟨_, _, .cons hi h⟩

lemma eq_iff (h : Build A s L f) (x y : ∀ i, A i) :
    f x = f y ↔ ∀ i ∈ s, x i = y i := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    rw [Finset.forall_mem_insert, ← ih]
    exact Prod.ext_iff


lemma surjective (h : Build A s L f) : Function.Surjective f := by
  induction h with
  | nil =>
    rintro ⟨⟩
    exact ⟨fun i => Classical.ofNonempty, rfl⟩
  | @cons s i L f hi h ih =>
    rintro ⟨a, l⟩
    obtain ⟨x, rfl⟩ := ih l
    refine ⟨Function.update x i a, Prod.ext (Function.update_self ..) ((h.eq_iff ..).mpr ?_)⟩
    intro j hj
    exact Function.update_of_ne (by rintro rfl; exact hi hj) _ _

lemma isMap_iff (h : Build A s L f) (B : Lab K) (g : B → ∀ i, A i) :
    B.IsMap L (fun x => f (g x)) ↔ ∀ i ∈ s, B.IsMap (A i) (fun x => g x i) := by
  induction h with
  | nil => exact iff_of_true (.const ..) (by simp)
  | cons _ _ ih =>
    rw [Finset.forall_mem_insert, ← ih]
    exact ⟨fun H => ⟨H.fst_comp, H.snd_comp⟩, fun H => H.1.pair H.2⟩

variable [Fintype ι]

lemma bijective (h : Build A Finset.univ L f) : Function.Bijective f :=
  ⟨fun _ _ hxy => funext fun i => (h.eq_iff ..).mp hxy i (Finset.mem_univ _), h.surjective⟩

end Build


lemma exists_parts [Finite ι] (A : ι → Lab K) : ∃ L, Nonempty (Parts L A) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨L, f, hf⟩ := Build.exists_pack A Finset.univ
  let e := Equiv.ofBijective f hf.bijective
  refine ⟨L, ⟨(⟨fun i l => e.symm l i, ?_, e.symm.bijective⟩ : Parts L A)⟩⟩
  intro i
  apply (hf.isMap_iff L e.symm).mp _ i (Finset.mem_univ _)
  change L.IsMap L fun x => e (e.symm x)
  simpa only [e.apply_symm_apply] using! IsMap.id L

/-- Universal property of a finite product. -/
lemma isMap_iff [Finite ι] (B : Lab K) (g : B → L) :
    B.IsMap L g ↔ ∀ i, B.IsMap (A i) (fun b => p.get i (g b)) := by
  refine ⟨fun h i => (p.isMap i).comp h, ?_⟩
  intro h
  classical
  let := Fintype.ofFinite ι
  obtain ⟨L', f, hf⟩ := Build.exists_pack A Finset.univ
  let e := p.equiv.trans (Equiv.ofBijective f hf.bijective)
  have he : L.IsMap L' e := (hf.isMap_iff L p.equiv).mpr fun i _ => p.isMap i
  have hg : B.IsMap L' (fun b => e (g b)) :=
    (hf.isMap_iff B (p.equiv ∘ g)).mpr fun i _ => h i
  simpa only [e.symm_apply_apply] using he.symm.comp hg

variable {L' : Lab K} {A' : ι → Lab K}

/-- Gate between product labels from gates on components. -/
def congrGate [Finite ι] (q : Parts L' A') (e : ∀ i, Gate (A i) (A' i)) :
    Gate L L' where
  toEquiv := (p.equiv.trans (Equiv.piCongrRight fun i => (e i).toEquiv)).trans q.equiv.symm
  isMap' := (q.isMap_iff ..).mpr fun i => by
    change L.IsMap (A' i) (fun l => q.get i (q.equiv.symm (fun j => e j (p.get j l))))
    simp only [get_equiv_symm]
    exact (e i).isMap.comp (p.isMap i)

@[simp] lemma get_congrGate [Finite ι] (q : Parts L' A') (e : ∀ i, Gate (A i) (A' i))
    (i : ι) (l : L) : q.get i (p.congrGate q e l) = e i (p.get i l) :=
  q.get_equiv_symm i (fun j => e j (p.get j l))

@[simp] lemma get_congrGate_symm [Finite ι] (q : Parts L' A') (e : ∀ i, Gate (A i) (A' i))
    (i : ι) (l : L') : p.get i ((p.congrGate q e).symm l) = (e i).symm (q.get i l) :=
  p.get_equiv_symm i (fun j => (e j).symm (q.get j l))

/-- Grouping two products. -/
def prod (q : Parts L' A') : Parts (L.prod L') (fun i => (A i).prod (A' i)) where
  get i l := (p.get i l.1, q.get i l.2)
  isMap i := (p.isMap i).prod (q.isMap i)
  bij := by
    constructor
    · intro x y h
      have h' (i : ι) := Prod.mk.inj (congrFun h i)
      exact Prod.ext (p.eq_of_get_eq fun i => (h' i).1) (q.eq_of_get_eq fun i => (h' i).2)
    · intro f
      obtain ⟨l, hl⟩ := p.bij.2 (fun i => (f i).1)
      obtain ⟨l', hl'⟩ := q.bij.2 (fun i => (f i).2)
      exact ⟨(l, l'), funext fun i => Prod.ext (congrFun hl i) (congrFun hl' i)⟩

@[simp] lemma prod_get (q : Parts L' A') (i : ι) (l : L.prod L') :
    (p.prod q).get i l = (p.get i l.1, q.get i l.2) := rfl

/-- Relabel the indices. -/
def reindex {κ : Type*} (e : κ ≃ ι) : Parts L (fun j => A (e j)) where
  get j := p.get (e j)
  isMap j := p.isMap (e j)
  bij := by
    exact (Equiv.piCongrLeft (fun i => (A i).carrier) e).symm.bijective.comp p.bij

@[simp] lemma reindex_get {κ : Type*} (e : κ ≃ ι) (j : κ) :
    (p.reindex e).get j = p.get (e j) := rfl

end Parts
end OAI.NumberTheory.Langlands.Lab
