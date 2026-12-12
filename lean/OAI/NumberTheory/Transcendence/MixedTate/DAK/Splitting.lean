module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Max

/-!
# Sequences giving direct sum isomorphisms
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

variable {A A' : ℕ → Type*} {B B' : Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (A' n)]
  [AddCommGroup B] [AddCommGroup B']

def Splitting (f : ∀ n, A n →+ B) : Prop :=
  Bijective (DirectSum.toAddMonoid f)

namespace Splitting

open DirectSum

variable {f : ∀ n, A n →+ B} {f' : ∀ n, A' n →+ B'}

lemma of_filtration (f : ∀ n, A n →+ B) (Z : ℕ → AddSubgroup B) (start : Z 0 ≤ ⊥)
    (next : ∀ n, Z n ≤ Z (n+1)) (union : ∀ b : B, ∃ n, b ∈ Z n)
    (le : ∀ n a, f n a ∈ Z (n+1))
    (gen : ∀ n b, b ∈ Z (n+1) → ∃ a, b - f n a ∈ Z n)
    (free : ∀ n a, f n a ∈ Z n → a = 0) : Splitting f := by
  classical
  have mono : Monotone Z := monotone_nat_of_le_succ next
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    rw [← sum_support_of x, map_sum] at hx
    simp only [toAddMonoid_of] at hx
    by_contra ne
    obtain ⟨n,hn,top⟩ := Finset.exists_max_image x.support id
      (Finset.nonempty_iff_ne_empty.mpr (mt DFinsupp.support_eq_empty.mp ne))
    apply DFinsupp.mem_support_iff.mp hn
    apply free
    rw [← Finset.add_sum_erase _ _ hn, add_eq_zero_iff_eq_neg] at hx
    rw [hx]
    exact neg_mem (sum_mem fun i hi => by
      obtain ⟨e,m⟩ := Finset.mem_erase.mp hi
      exact mono (show i+1 ≤ n from lt_of_le_of_ne (top _ m) e) (le i _))
  · intro b
    obtain ⟨n, h⟩ := union b
    induction n generalizing b with
    | zero => exact ⟨0, (map_zero _).trans (show b = 0 from start h).symm⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := gen n b h
      obtain ⟨x, hx⟩ := ih _ ha
      exact ⟨x + of A n a, by rw [map_add, hx, toAddMonoid_of, sub_add_cancel]⟩

def equiv (h : Splitting f) : (⨁ n, A n) ≃+ B :=
  AddEquiv.ofBijective _ h

def proj (h : Splitting f) (n) : B →+ A n :=
  (DFinsupp.evalAddMonoidHom n).comp h.equiv.symm.toAddMonoidHom

lemma symm_apply (h : Splitting f) (n a) : h.equiv.symm (f n a) = of A n a :=
  h.equiv.symm_apply_eq.mpr (toAddMonoid_of ..).symm

@[simp] lemma proj_self (h : Splitting f) (n a) : h.proj n (f n a) = a := by
  change (h.equiv.symm _) n = _
  rw [h.symm_apply]
  exact DFinsupp.single_eq_same

lemma proj_ne (h : Splitting f) {n m} (hne : n ≠ m) (a) : h.proj n (f m a) = 0 := by
  change (h.equiv.symm _) n = _
  rw [h.symm_apply]
  exact DFinsupp.single_eq_of_ne hne

lemma injective (h : Splitting f) (n) : Injective (f n) :=
  LeftInverse.injective (h.proj_self n)

@[elab_as_elim]
lemma induction (h : Splitting f) {p : B → Prop} (b : B) (zero : p 0)
    (single : ∀ n a, p (f n a)) (add : ∀ x y, p x → p y → p (x+y)) : p b := by
  obtain ⟨x,rfl⟩ := h.2 b
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero
  | of => rw [toAddMonoid_of]; exact single ..
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh

lemma congr (a : ∀ n, A n →+ A' n) (b : B →+ B') (ha : ∀ n, Bijective (a n)) (hb : Bijective b)
    (e : ∀ n x, b (f n x) = f' n (a n x)) : Splitting f ↔ Splitting f' := by
  let u : (⨁ n, A n) ≃+ (⨁ n, A' n) :=
    DFinsupp.mapRange.addEquiv (fun n => AddEquiv.ofBijective _ (ha n))
  have us (n x) : u (of A n x) = of A' n (a n x) :=
    DFinsupp.mapRange_single (f := fun n => a n) (hf := fun n => map_zero (a n)) ..
  unfold Splitting
  rw [← hb.of_comp_iff', ← u.bijective.of_comp_iff (toAddMonoid f')]
  refine iff_of_eq (congrArg Bijective (funext fun x => ?_))
  dsimp only [Function.comp_apply]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | of => rw [us, toAddMonoid_of, toAddMonoid_of, e]

lemma post (h : Splitting f) (b : B →+ B') (hb : Bijective b) :
    Splitting (fun n => b.comp (f n)) :=
  (congr (fun _ => .id _) b (fun _ => bijective_id) hb (by intros; rfl)).mp h

lemma proj_map (h : Splitting f) (h' : Splitting f') {r : ℕ → ℕ} (hr : Injective r)
    (a : ∀ n, A n →+ A' (r n)) (b : B →+ B') (e : ∀ n x, b (f n x) = f' (r n) (a n x))
    (n z) : h'.proj (r n) (b z) = a n (h.proj n z) := by
  induction z using h.induction with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | single m x =>
    rcases eq_or_ne n m with rfl|hn
    · rw [e, proj_self, proj_self]
    · rw [e, h'.proj_ne (hr.ne hn), h.proj_ne hn, map_zero]

end Splitting
end OAI.NumberTheory.Transcendence.MixedTate.DAK
