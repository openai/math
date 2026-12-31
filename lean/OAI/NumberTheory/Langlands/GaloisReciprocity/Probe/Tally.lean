module

public import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing over multisets

Notation helper `tally m f` with binder last. Used below for unnormalized
totals, e.g. the archimedean gamma shift cost of a multiset of parameters.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

variable {α β M N : Type*}

section
variable [AddCommMonoid M]

def tally (m : Multiset α) (f : α → M) : M := (m.map f).sum

variable (m m' : Multiset α) (f g : α → M)

@[simp] lemma tally_empty : tally 0 f = 0 := by simp [tally]

@[simp] lemma tally_singleton (a : α) : tally {a} f = f a := by simp [tally]

@[simp] lemma tally_cons (a : α) : tally (a ::ₘ m) f = f a + tally m f := by simp [tally]

@[simp] lemma tally_const (c : M) : tally m (fun _ => c) = m.card • c := by simp [tally]

@[simp] lemma tally_map (g : β → α) (n : Multiset β) :
    tally (n.map g) f = tally n (fun x => f (g x)) := by rw [tally, Multiset.map_map]; rfl

@[simp] lemma tally_replicate (n : ℕ) (a : α) :
    tally (Multiset.replicate n a) f = n • f a := by simp [tally]

lemma tally_add_left : tally (m + m') f = tally m f + tally m' f := by simp [tally]

lemma tally_add : tally m (fun x => f x + g x) = tally m f + tally m g :=
  Multiset.sum_map_add

lemma map_tally [AddCommMonoid N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (L : F) : L (tally m f) = tally m (fun x => L (f x)) :=
  (Multiset.sum_hom' ..).symm

lemma tally_congr {m : Multiset α} {f g : α → M} (h : ∀ x ∈ m, f x = g x) :
    tally m f = tally m g := by rw [tally, tally, Multiset.map_congr rfl h]

lemma tally_comm (n : Multiset β) (f : α → β → M) :
    tally m (fun x => tally n (f x)) = tally n (fun y => tally m (fun x => f x y)) :=
  Multiset.sum_map_sum_map ..

lemma tally_sum (s : Finset β) (f : α → β → M) :
    tally m (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, tally m (fun x => f x y) :=
  Multiset.sum_map_sum

lemma tally_bind (n : Multiset β) (g : β → Multiset α) :
    tally (n.bind g) f = tally n (fun y => tally (g y) f) := by
  rw [tally, Multiset.map_bind, Multiset.sum_bind]
  rfl

def tallyHom (f : α → M) : Multiset α →+ M :=
  ⟨⟨fun m => tally m f, tally_empty f⟩, fun _ _ => tally_add_left ..⟩

lemma tally_sum_left (s : Finset β) (m : β → Multiset α) :
    tally (∑ i ∈ s, m i) f = ∑ i ∈ s, tally (m i) f :=
  map_sum (tallyHom f) _ _

lemma tally_nsmul (n : ℕ) : tally (n • m) f = n • tally m f :=
  map_nsmul (tallyHom f) _ _

variable {m f g}

lemma tally_mono [PartialOrder M] [IsOrderedAddMonoid M] (h : ∀ x ∈ m, f x ≤ g x) :
    tally m f ≤ tally m g := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons x m ih =>
    rw [tally_cons, tally_cons]
    exact add_le_add (h _ (by simp)) (ih (fun x hx => h _ (Multiset.mem_cons_of_mem hx)))

lemma eq_of_tally_le [PartialOrder M] [IsOrderedCancelAddMonoid M]
    (h : ∀ x ∈ m, f x ≤ g x) (hle : tally m g ≤ tally m f) {x} (hx : x ∈ m) : f x = g x := by
  refine (h x hx).antisymm ?_
  obtain ⟨m,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [tally_cons, tally_cons] at hle
  have ht : tally m f ≤ tally m g :=
    tally_mono fun x hx => h x (Multiset.mem_cons_of_mem hx)
  exact le_of_add_le_add_right ((add_le_add_right ht _).trans hle)

variable (m f)

lemma tally_indicator [DecidableEq α] (a : α) :
    tally m (fun x => if x = a then f x else 0) = m.count a • f a := by
  rw [tally, Multiset.sum_map_eq_nsmul_single a (fun x hx _ => ite_eq_right hx), ite_eq_left rfl]

/-- Sum via any finite list without repetition covering the support. -/
lemma tally_eq_sum [DecidableEq α] [Fintype β] {e : β → α}
    (he : Function.Injective e) (hs : ∀ x ∈ m, x ∈ Set.range e) :
    tally m f = ∑ i, m.count (e i) • f (e i) := by
  simp_rw [← tally_indicator]
  rw [← tally_sum]
  refine tally_congr (fun x hx => ?_)
  obtain ⟨i,rfl⟩ := hs x hx
  rw [Finset.sum_eq_single i, ite_eq_left rfl]
  · exact fun j _ h => ite_eq_right (he.ne h.symm)
  · simp

end

lemma tally_sub [AddCommGroup M] (m : Multiset α) (f g : α → M) :
    tally m (fun x => f x - g x) = tally m f - tally m g :=
  Multiset.sum_map_sub ..

lemma tally_mul_left [NonUnitalNonAssocSemiring M] (m : Multiset α) (r : M) (f : α → M) :
    tally m (fun x => r * f x) = r * tally m f :=
  Multiset.sum_map_mul_left

lemma tally_mul_right [NonUnitalNonAssocSemiring M] (m : Multiset α) (r : M) (f : α → M) :
    tally m (fun x => f x * r) = tally m f * r :=
  Multiset.sum_map_mul_right

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
