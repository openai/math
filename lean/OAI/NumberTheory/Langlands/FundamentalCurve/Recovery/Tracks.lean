module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Relocating a pair of short tracks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow
open Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {N : Type} {m : N → Model k P}

open Cardinal

variable {D : Stage m}

theorem ct_le {y : Set P.I} (hy : y.Countable) : #y ≤ 𝔠 :=
  (mk_le_aleph0_iff.mpr hy).trans aleph0_le_continuum

theorem ct_lt {y : Set P.I} (hy : y.Countable) : #y < P.κ :=
  (ct_le hy).trans_lt P.large

/-- Word spot of a finite track. -/
abbrev spot (p : D.Rows) (y : Finset P.I) := y.map p.emb

@[simp] theorem spot_one (D : Stage m) (y) : spot (1 : D.Rows) y = y :=
  Finset.map_refl

theorem spot_mul (p q : D.Rows) (y) :
    spot (p*q) y = spot p (spot q y) := (Finset.map_map ..).symm

theorem spot_coe (p : D.Rows) (y) : (spot p y : Set P.I) = p '' y :=
  Finset.coe_map _ _

theorem spot_mono (p : D.Rows) {y z} (h : y ⊆ z) : spot p y ⊆ spot p z :=
  Finset.map_subset_map.mpr h

theorem spot_congr {p q : D.Rows} {y} (h : ∀ i ∈ y, p i = q i) :
    spot p y = spot q y :=
  Finset.coe_injective (by rw [spot_coe,spot_coe]; exact Set.image_congr fun i hi => h _ hi)


theorem fresh_spot (D : Stage m) (y z : Finset P.I) :
    ∃ p : D.Rows, Disjoint y (spot p z) := by
  obtain ⟨p,h⟩ := D.row_avoiding y (Pool.finite_small y)
  refine ⟨p,Finset.disjoint_right.mpr fun i hi => ?_⟩
  obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp hi
  exact h _

theorem bend (D : Stage m) {y z : Set P.I} (hy : y.Countable) (hz : z.Countable)
    (d : Disjoint y z) :
    ∃ p : D.Rows, (∀ i ∈ y, p i = i) ∧ ∀ i, p i ∉ z := by
  obtain ⟨q,h⟩ := D.row_avoiding _ (ct_lt (hy.union hz))
  obtain ⟨p,e,e'⟩ := Place.extend_of_disjoint (s := y)
    ⟨⟨Subtype.val,Subtype.val_injective⟩,fun _ => rfl⟩ q
    (fun i j g => h j (g ▸ Or.inl i.property))
  have fix i hi := show p i = i from e ⟨i,hi⟩
  refine ⟨p,fix,fun i => ?_⟩
  by_cases g : i ∈ y
  · rw [fix i g]; exact disjoint_left.mp d g
  · rw [e' i g]; exact fun iz => h i (.inr iz)


section

variable {y z : Set P.I}

private def duoFn (p q : D.Rows) : y ⊕ z → P.I := Sum.elim (fun i => p i) (fun i => q i)

private theorem duo_range (p q : D.Rows) :
    range (@duoFn _ _ _ _ _ _ _ y z p q) = p '' y ∪ q '' z := by
  simp [duoFn]
  change range (p ∘ (Subtype.val : y → _)) ∪ range (q ∘ (Subtype.val : z → _)) = _
  simp [Set.range_comp]

private theorem duo_inj {p q : D.Rows} (h : Disjoint (p '' y) (q '' z)) :
    Function.Injective (duoFn (y := y) (z := z) p q) := by
  rintro (i|i) (j|j) e
  · exact congrArg _ (Subtype.ext (p.injective e))
  · exact (disjoint_left.mp h (mem_image_of_mem p i.property)
      ⟨_,j.property,e.symm⟩).elim
  · exact (disjoint_left.mp h (mem_image_of_mem p j.property) ⟨_,i.property,e⟩).elim
  · exact congrArg _ (Subtype.ext (q.injective e))

/-- Relocate pair y,z from p,q to r,s. -/
theorem duo {p q r s : D.Rows}
    (d : Disjoint (p '' y) (q '' z)) (e : Disjoint (r '' y) (s '' z))
    (t : D.Rows)
    (out : ∀ i, i ∉ p '' y ∪ q '' z → t i ∉ r '' y ∪ s '' z) :
    ∃ u : D.Rows, (∀ i ∈ y, u (p i) = r i) ∧ (∀ i ∈ z, u (q i) = s i) ∧
      (∀ i, i ∉ p '' y ∪ q '' z → u i = t i) := by
  let a : y ⊕ z → P.I := duoFn p q
  let b : y ⊕ z → P.I := duoFn r s

  have ra : range a = _ := duo_range p q
  have rb : range b = _ := duo_range r s
  have ai : Function.Injective a := duo_inj d
  have bi : Function.Injective b := duo_inj e
  rw [← ra, ← rb] at out
  rw [← ra]
  have : ∀ i, ∃ j, (∀ k, a k = i → j = b k) ∧ (i ∉ range a → j = t i) ∧
      D.color j = D.color i := by
    intro i
    by_cases g : i ∈ range a
    · obtain ⟨k,rfl⟩ := g
      refine ⟨b k,fun l h => congrArg b (ai h.symm),fun h => (h (mem_range_self _)).elim,?_⟩
      cases k
      · exact (r.label _).trans (p.label _).symm
      · exact (s.label _).trans (q.label _).symm
    · exact ⟨_,fun k h => (g ⟨k,h⟩).elim,fun _ => rfl,t.label _⟩
  choose u f g c using this
  have v : Function.Injective u := by
    intro i j h
    rcases em (i ∈ range a) with ⟨k,rfl⟩|ni <;> rcases em (j ∈ range a) with ⟨l,rfl⟩|nj
    · rw [f _ _ rfl, f _ _ rfl] at h; exact congrArg a (bi h)
    · rw [g j nj] at h; exact (out j nj ⟨k,(f _ _ rfl).symm.trans h⟩).elim
    · rw [g i ni] at h; exact (out i ni ⟨l,(f _ _ rfl).symm.trans h.symm⟩).elim
    · rw [g j nj,g i ni] at h; exact t.injective h
  exact ⟨⟨⟨_,v⟩,c⟩,fun i hi => f _ (.inl ⟨i,hi⟩) rfl,fun i hi => f _ (.inr ⟨i,hi⟩) rfl,g⟩

theorem zip {p q r s : D.Rows} (hy : y.Countable) (hz : z.Countable)
    (d : Disjoint (p '' y) (q '' z)) (e : Disjoint (r '' y) (s '' z)) :
    ∃ u : D.Rows, (∀ i ∈ y, (u*p) i = r i) ∧ (∀ i ∈ z, (u*q) i = s i) := by
  obtain ⟨t,h⟩ := D.row_avoiding _ (ct_lt ((hy.image r).union (hz.image s)))
  obtain ⟨u,i,j,_⟩ := duo d e t (fun i _ => h i)
  exact ⟨u,i,j⟩

end

theorem zip_spot {p q r s : D.Rows} {y z}
    (d : Disjoint (spot p y) (spot q z)) (e : Disjoint (spot r y) (spot s z)) :
    ∃ u : D.Rows, (∀ i ∈ y, (u*p) i = r i) ∧ (∀ i ∈ z, (u*q) i = s i) := by
  rw [← Finset.disjoint_coe,spot_coe,spot_coe] at d e
  exact zip y.countable_toSet z.countable_toSet d e


def Apart (p q : D.Rows) : Prop := ∀ i j, p i ≠ q j

theorem Apart.disj {p q : D.Rows} (h : Apart p q) (y z) :
    Disjoint (p '' y) (q '' z) :=
  disjoint_left.mpr (by rintro _ ⟨i,_,rfl⟩ ⟨j,_,e⟩; exact h i j e.symm)

theorem Apart.disj_spot {p q : D.Rows} (h : Apart p q) (y z) :
    Disjoint (spot p y) (spot q z) := by
  rw [← Finset.disjoint_coe,spot_coe,spot_coe]
  exact h.disj ..

structure Tiles (p q : D.Rows) : Prop where
  apart : Apart p q
  fill (i) : i ∈ range p ∪ range q

theorem tiles (D : Stage m) : ∃ p q : D.Rows, Tiles p q := by
  obtain ⟨r,s,h⟩ := D.disjoint_columns
  have inj : Function.Injective (Sum.elim r s) := by
    rintro (i|i) (j|j) e
    · exact congrArg _ (r.injective e)
    · exact (h i j e).elim
    · exact (h j i e.symm).elim
    · exact congrArg _ (s.injective e)
  obtain ⟨f,⟨fi,fs⟩,c⟩ := Function.Embedding.schroeder_bernstein_of_rel inj Sum.inl_injective
    (fun i j => D.color j = Sum.elim D.color D.color i)
    (by rintro (i|i); exact r.label i; exact s.label i) (fun _ => rfl)
  let p : D.Rows := ⟨⟨_,fi.comp Sum.inl_injective⟩,fun i => c (.inl i)⟩
  let q : D.Rows := ⟨⟨_,fi.comp Sum.inr_injective⟩,fun i => c (.inr i)⟩
  refine ⟨p,q,fun i j e => (by cases fi e), fun i => ?_⟩
  obtain ⟨j,rfl⟩ := fs i
  cases j with
  | inl j => exact .inl ⟨j,rfl⟩
  | inr j => exact .inr ⟨j,rfl⟩

theorem Tiles.zip {p q r s : D.Rows} (h : Tiles p q) (g : Apart r s) :
    ∃ u : D.Rows, u*p = r ∧ u*q = s := by
  have hh i : i ∈ p '' univ ∪ q '' univ := by rw [image_univ,image_univ]; exact h.fill i
  obtain ⟨u,f,w,_⟩ := duo (h.apart.disj univ univ) (g.disj ..) 1
    (fun i e => (e (hh i)).elim)
  exact ⟨u,Place.ext fun _ => f _ trivial, Place.ext fun _ => w _ trivial⟩

theorem Apart.move {p q : D.Rows} (h : Apart p q) (r : D.Rows) : Apart (r*p) (r*q) :=
  fun i j => r.injective.ne (h i j)

theorem fork (D : Stage m) {y : Set P.I} (hy : y.Countable) :
    ∃ p q : D.Rows, (∀ i ∈ y, p i = i) ∧ (∀ i ∈ y, q i = i) ∧ Disjoint (p '' yᶜ) (q '' yᶜ) := by
  obtain ⟨r,s,h⟩ := D.disjoint_columns
  obtain ⟨t,avo⟩ := D.row_avoiding _ (ct_lt hy)
  have mk (u : D.Rows) : ∃ p : D.Rows, (∀ i ∈ y, p i = i) ∧ p '' yᶜ = (t*u) '' yᶜ := by
    obtain ⟨p,e,e'⟩ := Place.extend_of_disjoint (s := y)
      ⟨⟨Subtype.val,Subtype.val_injective⟩,fun _ => rfl⟩ (t*u)
      (fun i j g => avo (u j) (show (t*u) j ∈ y from g ▸ i.property))
    exact ⟨p,fun i hi => e ⟨i,hi⟩,image_congr fun i => e' i⟩
  obtain ⟨p,f,a⟩ := mk r
  obtain ⟨q,g,b⟩ := mk s
  exact ⟨p,q,f,g,by rw [a,b]; exact (Apart.move h t).disj ..⟩

theorem spot_disj (p : D.Rows) {y z : Finset P.I} (h : Disjoint y z) :
    Disjoint (spot p y) (spot p z) :=
  (Finset.disjoint_map _).mpr h

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
