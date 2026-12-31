module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Additive monoid of unitary classes

It is free on the unitary dual; multiplicities via hom dimension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

variable {G : Type*} [Group G] [TopologicalSpace G]
  (x y z : Class G) (u v : UDual G)

theorem homDim_comm : x.homDim y = y.homDim x :=
  x.semisimple.homDim_comm y.semisimple

@[simp] theorem homDim_zero_left : (0 : Class G).homDim x = 0 :=
  x.toClass.homDim_zero_left

@[simp] theorem homDim_zero_right : x.homDim 0 = 0 :=
  x.toClass.homDim_zero_right

@[simp] theorem homDim_add_left : (x + y).homDim z = x.homDim z + y.homDim z :=
  x.toClass.homDim_add_left y.toClass z.toClass

@[simp] theorem homDim_add_right : x.homDim (y + z) = x.homDim y + x.homDim z :=
  x.toClass.homDim_add_right y.toClass z.toClass

theorem homDim_mul_left : (x * y).homDim z = x.homDim (y.dual * z) :=
  x.toClass.homDim_mul_left y.toClass z.toClass

theorem homDim_mul_right : x.homDim (y * z) = (x * y.dual).homDim z :=
  x.toClass.homDim_mul_right y.toClass z.toClass

@[simp] theorem homDim_dual : x.dual.homDim y.dual = x.homDim y :=
  (x.toClass.homDim_dual y.toClass).trans (homDim_comm y x)

theorem homDim_eq_of_simple (hx : x.Simple) (hy : y.Simple) [Decidable (x = y)] :
    x.homDim y = if x = y then 1 else 0 := by
  have sx := x.simple_toClass.mpr hx
  split_ifs with h
  · subst y
    exact sx.homDim_self
  · exact sx.homDim_zero (y.simple_toClass.mpr hy) (fun e => h (ext e))

@[simp] theorem mult_zero : (0 : Class G).mult u = 0 := u.val.homDim_zero_right

@[simp] theorem mult_add : (x + y).mult u = x.mult u + y.mult u :=
  u.val.homDim_add_right x y

theorem mult_val [Decidable (u = v)] : u.val.mult v = if u = v then 1 else 0 := by
  classical
  rw [mult, homDim_comm, homDim_eq_of_simple u.val v.val u.simple v.simple]
  exact if_congr ⟨UDual.ext, congrArg UDual.val⟩ rfl rfl

@[simp] theorem mult_val_self : u.val.mult u = 1 := by
  classical
  rw [mult_val, ite_eq_left rfl]

/-- Multiplicity as an additive hom. -/
def multAddHom : Class G →+ ℕ where
  toFun x := x.mult u
  map_zero' := mult_zero u
  map_add' x y := mult_add x y u

@[simp] theorem multAddHom_apply : multAddHom u x = x.mult u := rfl

@[simp] theorem mult_sum {ι : Type*} (s : Finset ι) (w : ι → Class G) :
    (∑ i ∈ s, w i).mult u = ∑ i ∈ s, (w i).mult u :=
  map_sum (multAddHom u) w s

variable (G) in
/-- The sum of irreducibles. -/
def total : Multiset (UDual G) →+ Class G where
  toFun l := (l.map UDual.val).sum
  map_zero' := by simp
  map_add' _ _ := by simp

variable (l : Multiset (UDual G))

theorem total_apply : total G l = (l.map UDual.val).sum := rfl

@[simp] theorem total_singleton : total G {u} = u.val := by
  simp [total_apply]

@[simp] theorem total_cons : total G (u ::ₘ l) = u.val + total G l := by
  simp [total_apply]

theorem mult_total [DecidableEq (UDual G)] :
    (total G l).mult u = l.count u := by
  induction l using Multiset.induction with
  | empty => simp
  | cons v l ih =>
    rw [total_cons, mult_add, mult_val, ih, Multiset.count_cons]
    simp [eq_comm, add_comm]

theorem total_bijective : Function.Bijective (total G) := by
  classical
  constructor
  · intro l k h
    exact Multiset.ext.mpr fun u => by rw [← mult_total, ← mult_total, h]
  · intro z
    induction z using Class.induction with
    | zero => exact ⟨0, map_zero _⟩
    | step u y ih =>
      obtain ⟨l, rfl⟩ := ih
      exact ⟨_, total_cons u l⟩

variable (G) in
/-- Additive equivalence between classes and multisets of irreducibles. -/
def termsEquiv : Class G ≃+ Multiset (UDual G) :=
  (AddEquiv.ofBijective (total G) total_bijective).symm

/-- The irreducible constituents with multiplicities. -/
def terms : Multiset (UDual G) :=
  termsEquiv G x

@[simp] theorem termsEquiv_apply : termsEquiv G x = x.terms := rfl

@[simp] theorem termsEquiv_symm_apply : (termsEquiv G).symm l = total G l := rfl

@[simp] theorem terms_total : (total G l).terms = l :=
  (termsEquiv G).apply_symm_apply _

@[simp] theorem total_terms : total G x.terms = x :=
  (termsEquiv G).symm_apply_apply _

theorem sum_terms : (x.terms.map UDual.val).sum = x := total_terms x

@[simp] theorem terms_zero : (0 : Class G).terms = 0 := map_zero (termsEquiv G)

@[simp] theorem terms_add : (x + y).terms = x.terms + y.terms := map_add (termsEquiv G) x y

@[simp] theorem terms_sum {ι : Type*} (s : Finset ι) (w : ι → Class G) :
    (∑ i ∈ s, w i).terms = ∑ i ∈ s, (w i).terms :=
  map_sum (termsEquiv G) w s

@[simp] theorem terms_val : u.val.terms = {u} := by rw [← total_singleton, terms_total]

@[simp] theorem terms_inj : x.terms = y.terms ↔ x = y := (termsEquiv G).injective.eq_iff

@[simp] theorem count_terms [DecidableEq (UDual G)] :
    x.terms.count u = x.mult u := by rw [← mult_total, total_terms]

theorem mem_terms : u ∈ x.terms ↔ 0 < x.mult u := by
  classical
  rw [← count_terms, Multiset.count_pos]

theorem finite_mult_support : (Function.support x.mult).Finite := by
  classical
  have : Function.support x.mult = x.terms.toFinset := by
    ext u
    simp [Function.mem_support, mem_terms, Nat.pos_iff_ne_zero]
  rw [this]
  exact Finset.finite_toSet _

theorem mult_ext {x y : Class G} (h : ∀ u, x.mult u = y.mult u) : x = y := by
  classical
  rw [← terms_inj]
  exact Multiset.ext.mpr fun u => by rw [count_terms, count_terms, h]

end OAI.NumberTheory.Langlands.URep.Class
