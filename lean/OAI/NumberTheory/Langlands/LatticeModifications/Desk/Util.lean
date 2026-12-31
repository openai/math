module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Hom

/-!
# Utilities for symbolic support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk
open Collapse

variable {P Q : Desk}

/-- Ideal of certified zeros. -/
def nullIdeal (P : Desk) (r : List P.E) : Ideal P.Poly where
  carrier := {a | P.ZeroOn r a}
  zero_mem' := .zero r
  add_mem' := .add
  smul_mem' z _ h := .mul h z

variable {r r' : List P.E} {a b c : P.Poly} {d e : P.E} {s t w : P.Script}

lemma mem_nullIdeal : a ∈ P.nullIdeal r ↔ P.ZeroOn r a := Iff.rfl

namespace ZeroOn

lemma neg (h : P.ZeroOn r a) : P.ZeroOn r (-a) := (P.nullIdeal r).neg_mem h

lemma sub (h : P.ZeroOn r a) (i : P.ZeroOn r b) : P.ZeroOn r (a - b) :=
  (P.nullIdeal r).sub_mem h i

lemma smul (h : P.ZeroOn r a) (z : ℂ) : P.ZeroOn r (z • a) :=
  (P.nullIdeal r).smul_of_tower_mem z h

lemma symm (h : P.ZeroOn r (a - b)) : P.ZeroOn r (b - a) :=
  neg_sub a b ▸ h.neg

lemma trans (h : P.ZeroOn r (a - b)) (i : P.ZeroOn r (b - c)) :
    P.ZeroOn r (a - c) := sub_add_sub_cancel a b c ▸ h.add i

lemma larger (h : P.ZeroOn r a) (g : r ⊆ r') : P.ZeroOn r' a :=
  h.mono fun _ e => ⟨_,g e,.refl _⟩

lemma cons (h : P.ZeroOn r a) (d) : P.ZeroOn (d :: r) a :=
  h.larger (List.subset_cons_self ..)

lemma shrink (h : P.ZeroOn (d :: r) a) (i : ∃ g ∈ r, Dom g d) : P.ZeroOn r a := by
  refine h.mono ?_
  intro _ hf
  rcases List.mem_cons.mp hf with rfl|h'
  · exact i
  · exact ⟨_,h',.refl _⟩

lemma byCover (l : List P.E) (h : ∃ g ∈ r, Dom g l.sum)
    (u : ∀ f ∈ l, P.ZeroOn (f :: r) a) : P.ZeroOn r a := by
  induction l generalizing r with
  | nil => exact (.larger (.empty a) (by simp) : P.ZeroOn (0 :: r) a).shrink h
  | cons f l ih =>
    rw [List.sum_cons] at h
    refine .cover h (u f (by simp)) (ih ⟨_,by simp,.refl l.sum⟩ ?_)
    exact fun g hg => (u g (by simp [hg])).larger (by simp)

lemma byScript (h : P.Sound s) (r0 : r ≠ [])
    (u : ∀ f a', (f,a') ∈ s → P.ZeroOn (f :: r) a) : P.ZeroOn r a := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil r r0
  refine byCover _ ⟨d,hd,(P.dom_top d).trans h.cover⟩ ?_
  intro _ hf
  obtain ⟨⟨f,b⟩,i,rfl⟩ := List.mem_map.mp hf
  exact u f b i

end ZeroOn

lemma Sound.self (h : P.Sound s) : P.Agree s s := fun _ _ _ _ => h.overlap

lemma Agree.symm (h : P.Agree s t) : P.Agree t s :=
  fun _ _ _ _ i j => (h j i).symm.larger (by simp)

lemma Agree.trans (h : P.Agree s t) (i : P.Sound t) (g : P.Agree t w) : P.Agree s w := by
  intro _ _ _ _ hs hw
  exact .byScript i (by simp) fun _ _ ht =>
    ((h hs ht).larger (by simp)).trans ((g ht hw).larger (by simp))

lemma Agree.blend (h : P.Agree s t) (w : P.Script) : P.Blend s t 0 w := by
  intro _ _ _ _ _ _ hs ht _
  rw [zero_smul,add_zero]
  exact (h hs ht).larger (by simp)

@[simp] lemma mem_whole : (d,a) ∈ P.whole b ↔ d = P.top ∧ a = b := by simp [whole]

lemma sound_whole (P : Desk) (a) : P.Sound (P.whole a) := by
  constructor
  · simp [whole]
  · simp only [mem_whole]
    rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    rw [sub_self]; exact .zero _

lemma formula_whole (P : Desk) (a r) : P.Formula (P.whole a) r a := by
  intro _ _ i
  rw [(mem_whole.mp i).2,sub_self]
  exact .zero _

lemma congr_iff : P.Cong s t ↔
    ∃ c ∈ P.vertical, ∀ ⦃d e a b⦄, (d,a) ∈ s → (e,b) ∈ t → P.ZeroOn [d,e] (a - (b + c)) := by
  constructor
  · rintro ⟨c,h,i⟩
    refine ⟨c,h,?_⟩
    intro d e a b u v
    have j := i u v (mem_whole.mpr ⟨rfl,rfl⟩)
    rw [one_smul] at j
    exact (j.larger (r' := [P.top,d,e]) (by simp)).shrink ⟨d,by simp,P.dom_top d⟩
  · rintro ⟨c,h,i⟩
    refine ⟨c,h,?_⟩
    intro d e _ a b _ u v k
    rw [one_smul,(mem_whole.mp k).2]
    exact (i u v).larger (by simp)

lemma Agree.cong (h : P.Agree s t) : P.Cong s t := by
  refine congr_iff.mpr ⟨0,P.vertical.zero_mem,?_⟩
  simpa [Agree] using h

lemma Hom.vertical (f : P.Hom Q) (h : a ∈ P.vertical) : f.poly a ∈ Q.vertical := by
  have t : P.vertical ≤ Ideal.comap f.poly Q.vertical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d,rfl⟩
    change f.poly _ ∈ Q.vertical
    rw [poly_deriv, ← f.v]
    exact Ideal.subset_span ⟨_,rfl⟩
  exact t h

lemma Hom.cong (f : P.Hom Q) (h : P.Cong s t) : Q.Cong (f.script s) (f.script t) := by
  rw [congr_iff] at h ⊢
  obtain ⟨c,hc,i⟩ := h
  refine ⟨_,f.vertical hc,?_⟩
  intro _ _ _ _ u v
  obtain ⟨_,_,a,rfl,rfl⟩ := f.mem_script.mp u
  obtain ⟨_,_,b,rfl,rfl⟩ := f.mem_script.mp v
  rw [← map_add,← map_sub]
  exact f.zeroOn (i a b)

lemma doms_cons (h : ∀ f ∈ r, ∃ f' ∈ r', Dom f' f) :
    ∀ f ∈ d :: r, ∃ f' ∈ d :: r', Dom f' f := by
  intro f i
  rcases List.mem_cons.mp i with rfl|g
  · exact ⟨_,by simp,.refl _⟩
  obtain ⟨_,j,k⟩ := h f g
  exact ⟨_,by simp [j],k⟩

lemma Formula.mono (h : P.Formula s r a) (i : ∀ f ∈ r, ∃ f' ∈ r', Dom f' f) :
    P.Formula s r' a := fun _ _ g => (h g).mono (doms_cons i)

lemma Budget.mono {j c pay free dep} (h : P.Budget s j c pay r free dep)
    (i : ∀ f ∈ r, ∃ f' ∈ r', Dom f' f) : P.Budget s j c pay r' free dep := by
  induction h generalizing r' with
  | leaf h j => exact .leaf h (j.mono i)
  | cover h _ _ l k =>
      refine .cover ?_ (l (doms_cons i)) (k (doms_cons i))
      obtain ⟨_,hg,j⟩ := h
      obtain ⟨_,hg',e⟩ := i _ hg
      exact ⟨_,hg',e.trans j⟩
  | spend h _ _ l k => exact .spend h (l (doms_cons i)) (k i)

lemma Hom.budgetTop (f : P.Hom Q) {j c pay free dep pay' free'}
    (h : P.Budget s j c pay [P.top] free dep) (hp : Set.MapsTo f.depth pay pay')
    (hf : Set.MapsTo f.route.vec free free') :
    Q.Budget (f.script s) j c pay' [Q.top] free' dep :=
  (f.budget h hp hf).mono (by simpa using f.top)

end OAI.NumberTheory.Langlands.LatticeModifications.Desk
