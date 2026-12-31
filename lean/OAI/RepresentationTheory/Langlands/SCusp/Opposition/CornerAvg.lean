module

public import OAI.RepresentationTheory.Langlands.SCusp.Opposition.Corner
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Corner sums

Average operators in a representation of the unit group of a finite ring,
over subgroups `1+rect`.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Opposition

open Module

variable {R V : Type} [Ring R] [AddCommGroup V] [Module ℂ V]
variable {e f p q x y z : R} (π : Rˣ →* End ℂ V)

open scoped Classical in
def trans (x : R) : Rˣ :=
  if hx : x*x=0 then ⟨1+x, 1-x, by simp [add_mul,mul_sub,hx], by simp [sub_mul,mul_add,hx]⟩
  else 1

lemma trans_val (hx : x*x=0) : (trans x).val = 1+x := by
  rw [trans, dite_eq_left hx]

lemma trans_inv (hx : x*x=0) : ((trans x)⁻¹).val = 1-x := by
  rw [trans, dite_eq_left hx]; rfl

def act (x : R) := π (trans x)

lemma act_zero : act π 0 = 1 :=
  (congrArg π (show trans (0:R) = 1 from Units.ext (by simp [trans]))).trans (map_one π)

lemma Cut.act_add (h : Cut e f) (hx : InRect e f x) (hy : InRect e f y) (v) :
    act π (x+y) v = act π x (act π y v) := by
  have he : trans (x+y) = trans x * trans y := Units.ext (by
    rw [trans_val ((hx.add hy).sq h), Units.val_mul, trans_val (hx.sq h), trans_val (hy.sq h),
      add_mul, one_mul, mul_add, mul_one, hx.orth hy h.fe, add_zero, add_assoc, add_comm x])
  rw [act, he, map_mul]; rfl

/-- If `yx=0`, the commutator root. -/
lemma act_comm (hx : x*x=0) (hy : y*y=0) (ho : y*x=0) (v) :
    act π x (act π y v) = act π y (act π x (act π (x*y) v)) := by
  have hm : (x*y)*(x*y)=0 := by rw [← mul_assoc, mul_assoc x y x, ho, mul_zero, zero_mul]
  have he : trans x * trans y = trans y * (trans x * trans (x*y)) := Units.ext (by
    have hx' : x*(x*y)=0 := by rw [← mul_assoc, hx, zero_mul]
    have hy' : y*(x*y)=0 := by rw [← mul_assoc, ho, zero_mul]
    simp only [Units.val_mul, trans_val hx, trans_val hy, trans_val hm,
      add_mul, mul_add, one_mul, mul_one, hx', hy', ho, mul_zero]
    abel)
  change (π _ * π _) _ = _
  rw [← map_mul, he, map_mul, map_mul]
  rfl

def Holds (e f : R) (v : V) : Prop :=
  ∀ ⦃x⦄, InRect e f x → act π x v = v

variable [Finite R]

def count (e f : R) : ℂ := Fintype.card (rect e f)

lemma count_ne (e f : R) : count e f ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

lemma const_sum (e f : R) (v : V) :
    (∑ _ : rect e f, v) = count e f • v := by
  simp [count, Nat.cast_smul_eq_nsmul]

def avg (e f : R) : End ℂ V := ∑ x : rect e f, act π x

lemma avg_sum (e f : R) (v) : avg π e f v = ∑ x : rect e f, act π x v :=
  LinearMap.sum_apply ..

lemma Holds.avg {π : Rˣ →* End ℂ V} {v} (h : Holds π e f v) :
    Opposition.avg π e f v = count e f • v := by
  rw [avg_sum, ← const_sum]
  exact Finset.sum_congr rfl fun i _ => h (in_rect i)

lemma Cut.holds_avg (h : Cut e f) (v) : Holds π e f (avg π e f v) := by
  intro x hx
  rw [avg_sum, map_sum]
  exact Fintype.sum_equiv (Equiv.addLeft (⟨x,hx⟩ : rect e f)) _ _
    (fun y => (h.act_add π hx (in_rect y) v).symm)

lemma Cut.avg_act (h : Cut e f) (hx : InRect e f x) (v) :
    avg π e f (act π x v) = avg π e f v := by
  rw [avg_sum, avg_sum]
  exact Fintype.sum_equiv (Equiv.addRight (⟨x,hx⟩ : rect e f)) _ _
    (fun y => (h.act_add π (in_rect y) hx v).symm)

variable {π}

lemma zero_factor (M : End ℂ V) {v}
    (h : ∀ x, InRect e f x → M (act π x v) = M v)
    (hz : M (avg π e f v) = 0) :
    M v = 0 := by
  suffices count e f • M v = 0 by simpa [count_ne] using this
  rw [← const_sum, ← hz, avg_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => (h _ (in_rect x)).symm

end OAI.RepresentationTheory.Langlands.SCusp.Opposition
