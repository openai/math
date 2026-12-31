module

public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.DependsOn

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Preorder.Finite

/-!
# Cylinder values for the meter

Syntax for organizing MT contexts (Paper 7 tests-measurements). No geometry
in this file. `Ω` is the product of all variable alphabets; values are functions
on `Ω` involving only finitely many variables.

* `leaf i s A` is fresh; `i : ℕ` is an allocation key, `s` an angular sector
  (set of angles), A a finite abelian group.
* `frag s f` is a fragment.
* Phantom variables are for witnesses used only logically.
* `Cyl f`: f involves only finitely many variables.
* `Uses S f`: furthermore, these are built from leaves with allocation keys
  in S, using fragments no phantoms.
* `Raw S f`: just those leaves, no fragments either.

In particular values can be computed by arbitrary pointwise operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

abbrev L := Lab finiteKit
abbrev AL := ALab finiteKit
abbrev Cut := Set (Fin 4 × ℝ)

-- Implementation details: the fragment has to have at least one ancestor
-- leaf, so disjoint allocations give disjoint scripts. We use the zero
-- function as a fragment of any constant.
inductive Paid : AL → Type 1 where
 | leaf (i : ℕ) (s : Cut) (A : AL) : Paid A
 | frag (s : Cut) (A : AL) {n : ℕ} {α : Fin n → AL}
     (parents : ∀ i, Paid (α i)) (port : (∀ i, α i) → A)
     (hne : n ≠ 0) : Paid A

def Paid.keys {A : AL} : Paid A → Set ℕ
 | .leaf i .. => {i}
 | .frag _ _ ps .. => ⋃ i, (ps i).keys

-- Payload to leave room for witness requests (in any geometry).
inductive Var : AL → Type 1 where
 | paid {A : AL} (x : Paid A) : Var A
 | ghost (A B : AL) {n : ℕ} {α : Fin n → AL}
     (parents : ∀ i, Var (α i)) (port : (∀ i, α i) → A)
     (T : Type) (payload : T) : Var B

abbrev Slot := Σ A, Var A

abbrev Ω := (i : Slot) → i.1

def Var.slot {A : AL} (x : Var A) : Slot := ⟨_,x⟩
def Paid.slot {A : AL} (x : Paid A) : Slot := (Var.paid x).slot

def Var.eval {A : AL} (x : Var A) (ω : Ω) : A := ω x.slot

def Paid.eval {A : AL} (x : Paid A) (ω : Ω) : A := ω x.slot

def used (S : Set ℕ) : Set Slot :=
  {i | ∃ (A : AL) (x : Paid A), x.slot = i ∧ x.keys ⊆ S}

def raw (S : Set ℕ) : Set Slot :=
  {j | ∃ i s A, (Paid.leaf i s A).slot = j ∧ i ∈ S}

def leaf (i : ℕ) (s : Cut) (A : Type) [AddCommGroup A] [Finite A] : Ω → A :=
  (Paid.leaf i s (ALab.ofFinite A)).eval

variable {α β γ : Type*}

/-- Cylinder function using only variables in S. -/
def ReadsOnly (S : Set Slot) (f : Ω → α) : Prop :=
  ∃ s : Set Slot, s.Finite ∧ s ⊆ S ∧ DependsOn f s

abbrev Cyl : (Ω → α) → Prop := ReadsOnly Set.univ
abbrev Uses (S : Set ℕ) : (Ω → α) → Prop := ReadsOnly (used S)
abbrev Raw (S : Set ℕ) := ReadsOnly (α := α) (raw S)

lemma used_mono : Monotone used := by
  rintro _ _ h _ ⟨A, x, rfl, hx⟩
  exact ⟨A, x, rfl, hx.trans h⟩

lemma raw_mono : Monotone raw := by
  rintro _ _ h _ ⟨i, s, A, rfl, hi⟩
  exact ⟨i, s, A, rfl, h hi⟩

lemma raw_subset (S : Set ℕ) : raw S ⊆ used S := by
  rintro _ ⟨i, s, A, rfl, hi⟩
  exact ⟨A, _, rfl, by simpa only [Paid.keys, Set.singleton_subset_iff]⟩

namespace ReadsOnly

variable {S : Set Slot} {f : Ω → α}

lemma dependsOn (h : ReadsOnly S f) : DependsOn f S := by
  obtain ⟨_, _, h₁, h₂⟩ := h
  exact h₂.mono h₁

lemma extend {S' : Set Slot} (h : ReadsOnly S f) (hS : S ⊆ S') : ReadsOnly S' f := by
  obtain ⟨_, fs, h₁, h₂⟩ := h
  exact ⟨_,fs,h₁.trans hS,h₂⟩

lemma mono {S S' : Set ℕ} (h : Uses S f) (hS : S ⊆ S') : Uses S' f :=
  h.extend (used_mono hS)

lemma monoRaw {S S' : Set ℕ} (h : Raw S f) (hS : S ⊆ S') : Raw S' f :=
  h.extend (raw_mono hS)

lemma uses {S : Set ℕ} (h : Raw S f) : Uses S f :=
  h.extend (raw_subset _)

lemma cyl (h : ReadsOnly S f) : Cyl f :=
  h.extend (Set.subset_univ _)

lemma finite_range (h : ReadsOnly S f) : (Set.range f).Finite := by
  obtain ⟨s,hs,_,d⟩ := h
  have : Nonempty α := ⟨f 0⟩
  have : Finite s := hs
  obtain ⟨g,rfl⟩ := dependsOn_iff_exists_comp.mp d
  exact (Set.finite_range g).subset (Set.range_comp_subset_range _ _)

lemma eval {i : Slot} (hi : i ∈ S) :
    ReadsOnly S (fun ω => ω i) :=
  ⟨{i},Set.finite_singleton _, Set.singleton_subset_iff.mpr hi, fun _ _ h => h i rfl⟩

lemma const (a : α) : ReadsOnly S (fun _ => a) :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,dependsOn_const _⟩

lemma map (hf : ReadsOnly S f) (p : α → β) : ReadsOnly S (fun ω => p (f ω)) := by
  obtain ⟨s,f₀,hs,d⟩ := hf
  exact ⟨s,f₀,hs,fun _ _ h => congrArg p (d h)⟩

lemma pair {g : Ω → β} (hf : ReadsOnly S f) (hg : ReadsOnly S g) :
    ReadsOnly S (fun ω => (f ω, g ω)) := by
  obtain ⟨s,f₀,hs,d⟩ := hf
  obtain ⟨t,g₀,ht,e⟩ := hg
  exact ⟨s ∪ t,f₀.union g₀, Set.union_subset hs ht, fun _ _ h => Prod.ext
    (d.mono Set.subset_union_left h) (e.mono Set.subset_union_right h)⟩

lemma map₂ {g : Ω → β} (hf : ReadsOnly S f) (hg : ReadsOnly S g) (p : α → β → γ) :
    ReadsOnly S (fun ω => p (f ω) (g ω)) :=
  (hf.pair hg).map (Function.uncurry p)

lemma pi {ι : Type*} [Finite ι] {B : ι → Type*} {F : Ω → ∀ i, B i}
    (h : ∀ i, ReadsOnly S (fun ω => F ω i)) : ReadsOnly S F := by
  choose s fs hs d using h
  exact ⟨⋃ i, s i, Set.finite_iUnion fs, Set.iUnion_subset hs,
    fun _ _ h => funext fun i => (d i).mono (Set.subset_iUnion s i) h⟩

end ReadsOnly

lemma raw_leaf {S : Set ℕ} {i : ℕ} (hi : i ∈ S) {s A}
    [AddCommGroup A] [Finite A] : Raw S (leaf i s A) :=
  ReadsOnly.eval ⟨_, _, _, rfl, hi⟩

lemma uses_leaf {S : Set ℕ} {i : ℕ} (hi : i ∈ S) {s A}
    [AddCommGroup A] [Finite A] : Uses S (leaf i s A) :=
  (raw_leaf hi).uses


lemma ReadsOnly.minimal {f : Ω → α} (h : Cyl f) :
    ∃ s : Set Slot, s.Finite ∧ DependsOn f s ∧ ∀ t, DependsOn f t → s ⊆ t := by
  classical
  obtain ⟨s,fs,_,hs⟩ := h
  let S := {u : Set Slot | u ⊆ s ∧ DependsOn f u}
  have ff : S.Finite := fs.powerset.subset fun _i h => h.1
  obtain ⟨u,hu⟩ := ff.exists_minimalFor id _ ⟨s,Set.Subset.rfl,hs⟩
  have d : DependsOn f u := hu.1.2
  refine ⟨u,fs.subset hu.1.1,d,fun t ht => ?_⟩
  have dt : DependsOn f (u ∩ t) := by
    intro x y hxy
    let z : Ω := fun i => if i ∈ u then x i else y i
    calc
      f x = f z := d fun i hi => (ite_eq_left hi).symm
      _ = f y := ht fun i hi => by
        change (if i ∈ u then x i else y i) = y i
        split_ifs with h
        · exact hxy i ⟨h,hi⟩
        · rfl
  have hut : u ⊆ u ∩ t :=
    hu.2 ⟨Set.inter_subset_left.trans hu.1.1,dt⟩ Set.inter_subset_left
  exact hut.trans Set.inter_subset_right

lemma ReadsOnly.present {S : Set Slot} {f : Ω → α}
    (h : ReadsOnly S f) (ι : Type*) (p : ι → Slot) (hp : S ⊆ Set.range p) :
    ∃ (n : ℕ) (s : Fin n → ι) (q : (∀ i, (p (s i)).1) → α),
    (∀ ω, q (fun i => ω (p (s i))) = f ω) ∧
    ∀ t, DependsOn f t → ∀ i, p (s i) ∈ t := by
  classical
  obtain ⟨t,ft,d,m⟩ := h.cyl.minimal
  have : Fintype t := ft.fintype
  let e := Fintype.equivFin t
  have hi (i) := hp (m S h.dependsOn (e.symm i).property)
  choose s hs using hi
  let read (ω : Ω) : (∀ i, (p (s i)).1) := fun i => ω (p (s i))
  have fac : f.FactorsThrough read := by
    intro x y hxy
    apply d
    intro i hi
    have : p (s (e ⟨i,hi⟩)) = i := by rw [hs, Equiv.symm_apply_apply]
    rw [← this]
    exact congrFun hxy _
  have : Nonempty α := ⟨f 0⟩
  obtain ⟨q,hq⟩ := (Function.factorsThrough_iff _).mp fac
  exact ⟨_,s,q,fun ω => congrFun hq.symm ω,
    fun t d i => by rw [hs]; exact m t d (e.symm i).property⟩

abbrev Item := Σ A, Paid A

def Item.slot (p : Item) : Slot := p.2.slot

lemma Item.injective_slot : Function.Injective Item.slot := by
  rintro ⟨A, x⟩ ⟨B, y⟩ h
  cases h
  rfl

lemma Item.mem_used {S : Set ℕ} {x : Item} : x.slot ∈ used S ↔ x.2.keys ⊆ S := by
  constructor
  · rintro ⟨A,p,he,hp⟩
    have : (⟨A,p⟩ : Item) = x := Item.injective_slot he
    subst x
    exact hp
  · exact fun h => ⟨_,_,rfl,h⟩

def FragSpec (s : Cut) (A : AL) (f g : Ω → A) : Prop :=
  ((g = 0 ∧ ∃ a, f = fun _ => a)
   ∨ ∃ (n : ℕ) (ps : Fin n → Item) (q : (∀ i, (ps i).1) → A) (hne : n ≠ 0),
       f = (fun ω => q (fun i => ω (ps i).slot)) ∧
       g = (Paid.frag s A (fun i => (ps i).2) q hne).eval) ∧
  ∀ S, Uses S f → Uses S g

def fragOn (s : Cut) (A : AL) (f : Ω → A) : Ω → A :=
  Classical.epsilon (FragSpec s A f)

/-- An angular fragment of f (for real, i.e., nonphantom, values). -/
def frag (s : Cut) {A : Type} [AddCommGroup A] [Finite A] (f : Ω → A) : Ω → A :=
  fragOn s (ALab.ofFinite A) f

lemma fragOn_spec (s : Cut) (A : AL) {f : Ω → A} (h : Uses Set.univ f) :
    FragSpec s A f (fragOn s A f) := by
  apply Classical.epsilon_spec
  have hp : used Set.univ ⊆ Set.range Item.slot :=
    fun _ ⟨A,p,e,_⟩ => ⟨⟨A,p⟩,e⟩
  obtain ⟨n,ps,q,hq,m⟩ := h.present _ _ hp
  by_cases h0 : n = 0
  · subst n
    exact ⟨0,.inl ⟨rfl, q 0, funext fun ω =>
      (hq ω).symm.trans (congrArg q (funext fun i => Fin.elim0 i))⟩,fun _ _ => ReadsOnly.const _⟩
  · let i : Item := ⟨_, Paid.frag s A (fun j => (ps j).2) q h0⟩
    refine ⟨i.2.eval,.inr ⟨n,ps,q,h0,funext fun ω => (hq ω).symm,rfl⟩,fun S hS => ?_⟩
    apply ReadsOnly.eval (i := i.slot)
    rw [Item.mem_used]
    dsimp only [i]
    erw [Paid.keys]
    exact Set.iUnion_subset fun j => Item.mem_used.mp (m _ hS.dependsOn j)

lemma ReadsOnly.frag {S : Set ℕ} {A : Type} [AddCommGroup A] [Finite A]
    {f : Ω → A} (h : Uses S f) (s : Cut) : Uses S (MT.frag s f) :=
  (fragOn_spec _ _ (h.mono (Set.subset_univ _))).2 S h

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
