module

public import OAI.NumberTheory.Langlands.MassSplit

/-!
# Factor-through estimate for r
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat} {X Y Z W : C} (P : Price C) (p : ℝ)

/-- The arrow factors through an object costing at most `a`. -/
def RCheap (f : X ⟶ Y) (a : ℝ) : Prop :=
  ∃ (M : C) (i : X ⟶ M) (j : M ⟶ Y), i ≫ j = f ∧ P.r p M ≤ a

namespace RCheap

variable {P p} {f : X ⟶ Y} {a b : ℝ}

lemma mono (h : P.RCheap p f a) (e : a ≤ b) : P.RCheap p f b :=
  let ⟨_, _, _, eq, l⟩ := h
  ⟨_, _, _, eq, l.trans e⟩

lemma src (l : P.r p X ≤ a) : P.RCheap p f a :=
  ⟨_, 𝟙 _, _, Category.id_comp f, l⟩

lemma tgt (l : P.r p Y ≤ a) : P.RCheap p f a :=
  ⟨_, _, 𝟙 _, Category.comp_id f, l⟩

lemma pre (h : P.RCheap p f a) (g : W ⟶ X) : P.RCheap p (g ≫ f) a :=
  let ⟨_, i, j, eq, l⟩ := h
  ⟨_, g ≫ i, j, by rw [Category.assoc, eq], l⟩

lemma post (h : P.RCheap p f a) (g : Y ⟶ Z) : P.RCheap p (f ≫ g) a :=
  let ⟨_, i, j, eq, l⟩ := h
  ⟨_, i, j ≫ g, by rw [← Category.assoc, eq], l⟩

lemma add {g : X ⟶ Y} (h : P.RCheap p f a) (k : P.RCheap p g b) :
    P.RCheap p (f + g) (a + b) := by
  obtain ⟨M,i,j,rfl,l⟩ := h
  obtain ⟨N,u,v,rfl,d⟩ := k
  refine ⟨M ⊞ N, biprod.lift i u, biprod.desc j v, by rw [biprod.lift_desc], ?_⟩
  rw [P.r_biprod]
  exact add_le_add l d

lemma sum {ι : Type*} (s : Finset ι) {g : ι → (X ⟶ Y)} {e : ι → ℝ}
    (h : ∀ i, P.RCheap p (g i) (e i)) :
    P.RCheap p (∑ i ∈ s, g i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,0,0,by simp,(P.r_low (P.low_zero p (isZero_zero _))).le⟩
  | insert x _ hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x).add ih

/-- Factor a map using a factorization of its restriction, paying the
cost of the cone of the restriction arrow. -/
lemma enlarge {g : Y ⟶ Z} (t : C.tri f g) {u : Y ⟶ W}
    (h : P.RCheap p (f ≫ u) a) :
    P.RCheap p u (a + P.r p Z) := by
  obtain ⟨M,i,j,e,l⟩ := h
  obtain ⟨M',s⟩ := C.exists_susp M
  obtain ⟨V,q,v⟩ := C.cone (biprod.lift i f)
  obtain ⟨b,hb⟩ := (C.biprod_tri M Y).rot s
  have tv : C.ext M V Z := (v.oct_ext hb (k := b) (j := g) (by simpa)).rot' s
  obtain ⟨r,er⟩ := v.desc (k := biprod.desc (-j) u) (by simp [biprod.lift_desc, e])
  exact ⟨V, biprod.inr ≫ q, r, by rw [Category.assoc, er]; simp,
    (P.r_triangle p tv).trans (add_le_add l le_rfl)⟩

lemma of_tri {g : Y ⟶ Z} (t : C.tri f g) (h : P.RCheap p f a) :
    P.r p Y ≤ a + P.r p Z := by
  obtain ⟨_, i,j,e,l⟩ := (h.post (𝟙 _)).enlarge t
  exact (P.r_le_of_retract p ⟨i,j,e⟩).trans l

end RCheap

end OAI.NumberTheory.Langlands.Price
