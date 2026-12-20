module
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

/-- Region-indexed policy for accepting factors with a charge set.
Charges α, ambient (not necessarily commutative) algebra R. -/
structure Ledger (I α R : Type*) [Mul R] where
  allows : I → Set α → R → Prop
  mul {i c c' r s} : allows i c r → allows i c' s → Disjoint c c' →
    allows i (c ∪ c') (r*s)
  commute {i j c c' r s} : allows i c r → allows j c' s → i ≠ j → Commute r s

namespace Ledger

variable {I α R : Type*}

section Monoid
variable [Monoid R] (L : Ledger I α R)

/-- Pure arrangement: multiply approved factors at distinct regions. -/
inductive Batch : Set I → Set α → R → Prop
  | one : Batch ∅ ∅ 1
  | cons {i c r M c' s} (hr : L.allows i c r) (hs : Batch M c' s)
      (hi : i ∉ M) (hd : Disjoint c c') :
      Batch (insert i M) (c ∪ c') (r*s)

variable {L}

theorem Batch.pre {i c r} (hr : L.allows i c r)
    {M c' s} (hs : L.Batch M c' s) (hd : Disjoint c c') :
    L.Batch (insert i M) (c ∪ c') (r*s) := by
  induction hs with
  | one => exact .cons hr .one (by simp) hd
  | @cons j b x M d y hx hy hj dd ih =>
    obtain ⟨hcb,hcd⟩ := Set.disjoint_union_right.mp hd
    rcases eq_or_ne i j with rfl | h
    · rw [Set.insert_idem, ← Set.union_assoc, ← mul_assoc]
      exact .cons (L.mul hr hx hcb) hy hj (Set.disjoint_union_left.mpr ⟨hcd,dd⟩)
    · rw [(L.commute hr hx h).left_comm, Set.union_left_comm, Set.insert_comm]
      exact .cons hx (ih hcd) (by simp [Ne.symm h,hj])
        (Set.disjoint_union_right.mpr ⟨hcb.symm,dd⟩)

theorem Batch.mul {M c r N c' s} (hr : L.Batch M c r) (hs : L.Batch N c' s)
    (hd : Disjoint c c') : L.Batch (M ∪ N) (c ∪ c') (r*s) := by
  induction hr with
  | one => simpa
  | cons hx _ _ dd ih =>
    obtain ⟨dx,dy⟩ := Set.disjoint_union_left.mp hd
    rw [mul_assoc, Set.union_assoc, Set.insert_union]
    exact (ih dy).pre hx (Set.disjoint_union_right.mpr ⟨dd,dx⟩)

/-- Match in every context that works for pure batches. -/
def Safe (L : Ledger I α R) (P : R → Prop) (e : Set α) (x : R) : Prop :=
  ∀ r s, (∀ ⦃M c y⦄, L.Batch M c y → c ⊆ e → P (r*y*s)) → P (r*x*s)

variable {P : R → Prop} {e e' : Set α} {x y : R}

theorem Safe.mono (hx : L.Safe P e x) (h : e ⊆ e') : L.Safe P e' x :=
  fun r s t ↦ hx r s fun _ _ _ hm hc ↦ t hm (hc.trans h)

theorem safe_one : L.Safe P e 1 := fun _ _ t ↦ t .one (Set.empty_subset _)

theorem safe_of {i : I} (h : L.allows i e x) : L.Safe P e x :=
  fun _ _ t ↦ t (M := insert i ∅) (c := e)
    (by simpa using Batch.cons h .one (by simp) (by simp)) (Set.Subset.refl _)

theorem Safe.mul (hx : L.Safe P e x) (hy : L.Safe P e' y) (hd : Disjoint e e') :
    L.Safe P (e ∪ e') (x*y) := by
  intro r s t
  rw [← mul_assoc r, mul_assoc]
  apply hx
  intro M c x hx' hc
  rw [← mul_assoc]
  apply hy
  intro N d y hy' hd'
  rw [mul_assoc r x y]
  exact t (hx'.mul hy' (hd.mono hc hd')) (Set.union_subset_union hc hd')

theorem Safe.check (hx : L.Safe P e x) (h : ∀ ⦃M c y⦄, L.Batch M c y → P y) :
    P x := by
  simpa using hx 1 1 (fun _ _ _ b _ ↦ by simpa using h b)

end Monoid
