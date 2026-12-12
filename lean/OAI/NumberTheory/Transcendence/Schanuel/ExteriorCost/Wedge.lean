module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch

/-!
# Koszul signs for exterior products

A binary array records which sites are occupied in each mode. Counting inversions modulo two
gives the Koszul signs for reordering and merging modes, and for taking exterior products on
disjoint sets of sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

abbrev Bit := ZMod 2
abbrev Row (I : Type) := I → Bit
abbrev Col (n : ℕ) := Row (Fin n)
abbrev Sheet (I : Type) (n : ℕ) := I → Col n

variable {n : ℕ} {I : Type}

def sign (b : Bit) : ℂ := if b = 0 then 1 else -1

@[simp] lemma val_one : (1 : Bit).val = 1 := rfl

lemma cases_bit (b : Bit) : b = 0 ∨ b = 1 := by
  revert b; decide

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := rfl

@[simp] lemma sign_ne_zero (b : Bit) : sign b ≠ 0 := by unfold sign; split <;> simp

lemma bit_double (b : Bit) : b+b = 0 := by revert b; decide

lemma sign_add (b c : Bit) : sign (b+c) = sign b * sign c := by
  rcases cases_bit b with rfl|rfl <;> rcases cases_bit c with rfl|rfl <;> simp [bit_double]

@[simp] lemma sign_sign (b) : sign b * sign b = 1 := by rw [← sign_add, bit_double, sign_zero]

lemma sign_sum (s : Finset I) (f : I → Bit) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

def hammingWeight [Fintype I] (x : Row I) := ∑ i, (x i).val
def parity [Fintype I] (x : Row I) := ∑ i, x i

@[simp] lemma cast_hammingWeight [Fintype I] (x : Row I) : ((hammingWeight x : ℕ) : Bit) = parity x := by simp [hammingWeight, parity]

def row (X : Sheet I n) (a : Fin n) : Row I := fun i => X i a

def blade (i : I) : Row I := fun j => if j = i then 1 else 0

@[simp] lemma blade_self (i : I) : blade i i = 1 := ite_eq_left rfl

@[simp] lemma blade_other {i j : I} (h : j ≠ i) : blade i j = 0 := ite_eq_right h

lemma blade_injective : Function.Injective (blade (I := I)) := by
  intro i j hij
  by_contra h
  simpa [h] using congrFun hij i

lemma blade_of_light [Fintype I] {x : Row I} (hx : hammingWeight x ≤ 1) {i} (hi : x i ≠ 0) :
    x = blade i := by
  have he := (cases_bit _).resolve_left hi
  unfold hammingWeight at hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he] at hx
  simp at hx
  ext j
  by_cases hj : j = i
  · subst j; simp [he]
  · rw [blade_other hj]
    exact hx j hj

lemma sum_blade [Fintype I] {R : Type} [Semiring R] (i : I) (f : I → R) :
    ∑ j, f j * ((blade i j).val : R) = f i := by simp [blade, apply_ite]

@[simp] lemma hammingWeight_blade [Fintype I] (i : I) : hammingWeight (blade i) = 1 := by simp [hammingWeight, blade, apply_ite]

@[simp] lemma hammingWeight_zero [Fintype I] : hammingWeight (0 : Row I) = 0 := by simp [hammingWeight]

@[simp] lemma hammingWeight_one [Fintype I] : hammingWeight (1 : Row I) = Fintype.card I := by simp [hammingWeight]

lemma hammingWeight_eq_one [Fintype I] (x : Row I) : hammingWeight x = 1 ↔ ∃ i, x = blade i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! he
      simp [hammingWeight, he] at h
    exact ⟨i, blade_of_light h.le hi⟩
  · rintro ⟨i,rfl⟩
    simp

def Single (A : Finset I) (x : Row I) : Prop := ∃ i ∈ A, x = blade i

def Active (A : Finset I) (X : Sheet I n) : Prop := ∀ a, Single A (row X a)

def wave (A : Finset I) (x : Row I) : ℂ := if Single A x then 1 else 0

lemma wave_iff {A : Finset I} {x} : wave A x ≠ 0 ↔ Single A x := by simp [wave]

@[simp] lemma single_blade {A : Finset I} {i} : Single A (blade i) ↔ i ∈ A := by
  simp [Single, blade_injective.eq_iff]

lemma Single.hammingWeight_eq [Fintype I] {A : Finset I} {x} (h : Single A x) : hammingWeight x = 1 := by
  obtain ⟨i,_,rfl⟩ := h
  exact hammingWeight_blade i

lemma Single.off {A : Finset I} {x} (h : Single A x) {i} (hi : i ∉ A) : x i = 0 := by
  obtain ⟨j,hj,rfl⟩ := h
  exact blade_other (by rintro rfl; exact hi hj)

lemma single_mk [Fintype I] {A : Finset I} {x : Row I} (hw : hammingWeight x = 1)
    (hx : ∀ i, i ∉ A → x i = 0) : Single A x := by
  obtain ⟨i,rfl⟩ := (hammingWeight_eq_one x).mp hw
  rw [single_blade]
  by_contra hi
  simpa using hx i hi

lemma Active.off {A : Finset I} {X : Sheet I n} (h : Active A X) {i} (hi : i ∉ A) :
    X i = 0 :=
  funext fun a => (h a).off hi

lemma Active.sum_eq [Fintype I] {A : Finset I} {X : Sheet I n} (h : Active A X) :
    ∑ i, X i = (1 : Col n) := by
  ext a
  simpa [parity, row] using congrArg (Nat.cast (R := Bit)) (h a).hammingWeight_eq

lemma Active.sum_hammingWeight [Fintype I] {A : Finset I} {X : Sheet I n} (h : Active A X) :
    ∑ i, hammingWeight (X i) = n := by
  rw [show ∑ i, hammingWeight (X i) = ∑ a, hammingWeight (row X a) from Finset.sum_comm]
  simp [fun a => (h a).hammingWeight_eq]

/-! ### Inversion signs -/

section

variable [Fintype I] [LinearOrder I]

/-- Sum on the strict upper triangle. -/
def upper (f : I → I → Bit) := ∑ i, ∑ j with i < j, f i j

lemma upper_congr {f g : I → I → Bit} (h : ∀ i j, i < j → f i j = g i j) :
    upper f = upper g :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => h i j (Finset.mem_filter.mp hj).2

lemma upper_add (f g : I → I → Bit) :
    upper (fun i j => f i j + g i j) = upper f + upper g := by
  simp [upper,Finset.sum_add_distrib]

lemma upper_sum {J : Type} [Fintype J] (f : J → I → I → Bit) :
    upper (fun i j => ∑ a, f a i j) = ∑ a, upper (f a) := by
  unfold upper
  rw [Finset.sum_comm (γ := J)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_triangles (f : I → I → Bit) :
    ∑ i, ∑ j, f i j =
      upper (fun i j => f i j + f j i) + ∑ i, f i i := by
  rw [upper_add]
  simp only [upper, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0),
    show (∑ i, f i i) = ∑ i, ∑ j, if i = j then f i j else 0 by simp]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.not_gt,h.ne]
  · simp
  · simp [h,h.not_gt,Ne.symm h.ne]

def cross (x y : Row I) := upper (fun i j => x j * y i)

lemma cross_add_left (x y z : Row I) : cross (x+y) z = cross x z + cross y z := by
  simp [cross,add_mul,upper_add]

lemma cross_add_right (x y z : Row I) : cross x (y+z) = cross x y + cross x z := by
  simp [cross,mul_add,upper_add]

@[simp] lemma cross_zero_left (x : Row I) : cross 0 x = 0 := by simp [cross,upper]
@[simp] lemma cross_zero_right (x : Row I) : cross x 0 = 0 := by simp [cross,upper]

lemma cross_sum_left {J : Type} [Fintype J] (f : J → Row I) (x) :
    cross (∑ j, f j) x = ∑ j, cross (f j) x := by
  simp [cross, Finset.sum_mul, upper_sum]

lemma cross_sum_right {J : Type} [Fintype J] (f : J → Row I) (x) :
    cross x (∑ j, f j) = ∑ j, cross x (f j) := by
  simp [cross, Finset.mul_sum, upper_sum]

lemma cross_swap (x y : Row I) :
    cross y x = cross x y + parity x * parity y + ∑ i, x i * y i := by
  have e : parity x * parity y = cross y x + cross x y + ∑ i, x i * y i := by
    rw [parity, parity, Finset.sum_mul_sum, sum_triangles, upper_add, cross, cross]
    simp [mul_comm]
  rw [e]
  ring_nf; simp [show (2 : Bit) = 0 by decide]

lemma cross_blade (i j : I) : cross (blade i) (blade j) = if j < i then 1 else 0 := by
  unfold cross upper
  simp [blade, eq_comm]

/-- Inversions from row to column reading. -/
def braid (X : Sheet I n) := upper (fun i j => cross (X i) (X j))

omit [Fintype I] [LinearOrder I] in
lemma Active.cross_switch {A : Finset I} {X : Sheet I n} (h : Active A X) {i j} (hne : i ≠ j) :
    cross (X j) (X i) = cross (X i) (X j) + parity (X i) * parity (X j) := by
  have z (a) : X i a * X j a = 0 := by
    obtain ⟨k,_,e⟩ := h a
    change row X a i * row X a j = 0
    rw [e]
    by_cases hi : i = k
    · subst k
      simp [Ne.symm hne]
    · simp [hi]
  rw [cross_swap]
  simp [z]

lemma braid_add (X Y : Sheet I n) :
    braid (X+Y) + (∑ a, cross (row X a) (row Y a)) =
      braid X + braid Y + cross (∑ i, X i) (∑ i, Y i) +
        (∑ i, cross (X i) (Y i)) + cross (fun i => parity (X i)) (fun i => parity (Y i)) := by
  rw [cross_sum_left]
  simp_rw [cross_sum_right]
  rw [sum_triangles, ← add_assoc, add_assoc _ (∑ i, cross (X i) (Y i)) (∑ i, cross (X i) (Y i)), bit_double, add_zero]
  rw [show (∑ a, cross (row X a) (row Y a)) = upper (fun i j => ∑ a, X j a * Y i a) from
    (upper_sum (fun a i j => X j a * Y i a)).symm, cross.eq_def (fun i => parity (X i))]
  simp only [braid, ← upper_add]
  refine upper_congr fun i j _ => ?_
  rw [Pi.add_apply, Pi.add_apply, cross_add_left, cross_add_right, cross_add_right,
    cross_swap (X j) (Y i)]
  ring_nf
  simp [show (2 : Bit) = 0 by decide]

def twist (n : ℕ) (u : Row I → ℂ) (X : Sheet I n) :=
  sign (braid X) * ∏ a, u (row X a)

lemma twist_iff (u : Row I → ℂ) (X : Sheet I n) :
    twist n u X ≠ 0 ↔ ∀ a, u (row X a) ≠ 0 := by
  simp [twist, Finset.prod_eq_zero_iff]

lemma twist_wave_iff (A : Finset I) (X : Sheet I n) :
    twist n (wave A) X ≠ 0 ↔ Active A X := by simp only [twist_iff, Active, wave_iff]

lemma Active.twist_eq {A : Finset I} {X : Sheet I n} (h : Active A X) :
    twist n (wave A) X = sign (braid X) := by
  simp [twist, wave, show ∀ a, Single A (row X a) from h]

lemma twist_ne_zero (n) {u : Row I → ℂ} (hu : u ≠ 0) : twist n u ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨fun i _ => x i, (twist_iff ..).mpr (fun _ => hx)⟩

end

lemma wave_ne_zero {A : Finset I} (hA : A.Nonempty) : wave A ≠ 0 := by
  obtain ⟨i,hi⟩ := hA
  exact Function.ne_iff.mpr ⟨blade i, wave_iff.mpr (single_blade.mpr hi)⟩

/-! ### Routing and coalescing

We route along an arbitrary map of slots. Several origins
can coalesce. We erase inactive slots first.
-/

def mask (A : Finset I) (X : Sheet I n) : Sheet I n :=
  fun i => if i ∈ A then X i else 0

lemma mask_eq {A : Finset I} {X : Sheet I n} (h : ∀ i, i ∉ A → X i = 0) :
    mask A X = X :=
  funext fun i => by by_cases hi : i ∈ A <;> simp [mask,hi,h]

section

variable [Fintype I] {J : Type}

def fiber (f : I → J) (j : J) := Finset.univ.filter (fun i => f i = j)

def route (f : I → J) (X : Sheet I n) : Sheet J n :=
  fun j => ∑ i, if f i = j then X i else 0

def collisionFree (f : I → J) (X : Sheet I n) (j : J) : Prop :=
  ∀ a, ∑ i ∈ fiber f j, (X i a).val = (route f X j a).val

lemma route_fiber (f : I → J) (X : Sheet I n) (j : J) :
    route f X j = ∑ i ∈ fiber f j, X i := (Finset.sum_filter ..).symm

@[simp] lemma mem_fiber {f : I → J} {j i} : i ∈ fiber f j ↔ f i = j := by simp [fiber]

lemma route_at {X : Sheet I n} {i a} (h : row X a = blade i) (f : I → J) :
    row (route f X) a = blade (f i) := by
  ext j
  have e (k) : X k a = blade i k := congrFun h k
  simp [row, route_fiber, e, blade, eq_comm]

lemma Active.route_active {A : Finset I} {B : Finset J} {X : Sheet I n}
    (h : Active A X) {f : I → J} (hf : ∀ i ∈ A, f i ∈ B) :
    Active B (route f X) := by
  intro a
  obtain ⟨i,hi,e⟩ := h a
  rw [route_at e, single_blade]
  exact hf i hi

lemma Active.free {A : Finset I} {X : Sheet I n} (h : Active A X)
    (f : I → J) (j) : collisionFree f X j := by
  intro a
  obtain ⟨i,_,e⟩ := h a
  change (∑ k ∈ fiber f j, (row X a k).val) = (row (route f X) a j).val
  rw [route_at e, e]
  simp [blade, apply_ite, eq_comm]

lemma fiber_identity [Fintype J] (f : I → J) {M : Type} [AddCommMonoid M] (g : J → I → M) :
    ∑ j, ∑ i ∈ fiber f j, g j i = ∑ i, g (f i) i := by
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma active_of_route [Fintype J] {f : I → J} {A : Finset I} {B : Finset J} {X : Sheet I n}
    (hoff : ∀ i, i ∉ A → X i = 0) (hfree : ∀ j, collisionFree f X j)
    (h : Active B (route f X)) : Active A X := by
  intro a
  apply single_mk _ (fun i hi => congrFun (hoff i hi) a)
  unfold hammingWeight
  rw [← fiber_identity f (fun _ i => (X i a).val)]
  simp only [fun j => hfree j a]
  exact (h a).hammingWeight_eq

variable [LinearOrder I] [LinearOrder J]

def internal (f : I → J) (X : Sheet I n) (z : J) :=
  upper (fun i j => if f i = z ∧ f j = z then cross (X i) (X j) else 0)

def reversal (f : I → J) (p : Row I) := upper (fun i j => if f j < f i then p i * p j else 0)

lemma internal_congr {f : I → J} {X X' : Sheet I n} {z : J}
    (h : ∀ i, f i = z → X i = X' i) : internal f X z = internal f X' z := by
  apply upper_congr
  intro i j _
  split
  · rename_i e
    rw [h i e.1, h j e.2]
  · rfl

variable [Fintype J]

lemma sum_internal (f : I → J) (X : Sheet I n) :
    ∑ z, internal f X z = upper (fun i j => if f j = f i then cross (X i) (X j) else 0) := by
  unfold internal
  rw [← upper_sum]
  apply upper_congr
  intro i j _
  simp [ite_and]

omit [LinearOrder I] in
lemma braid_route (f : I → J) (X : Sheet I n) :
    braid (route f X) = ∑ i, ∑ j, if f i < f j then cross (X i) (X j) else 0 := by
  simp_rw [braid, upper, route, cross_sum_left, cross_sum_right]
  simp_rw [Finset.sum_comm (γ := J) (α := I)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (f i)]
  · simp [apply_ite]
    split <;> grind
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma Active.braid_route {A : Finset I} {X : Sheet I n} (h : Active A X) (f : I → J) :
    braid (route f X) + (∑ z, internal f X z) =
      braid X + reversal f (fun i => parity (X i)) := by
  rw [sum_internal, ExteriorCost.braid_route, sum_triangles]
  simp only [lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [← upper_add, braid, reversal, ← upper_add]
  refine upper_congr fun i j hij => ?_
  rcases lt_trichotomy (f i) (f j) with hl|he|hr
  · simp [hl,hl.not_gt,Ne.symm hl.ne]
  · simp [he]
  · simp [hr,hr.not_gt,hr.ne,h.cross_switch hij.ne]

end

/-! ### Exterior multiplication -/

/-- Slot/coordinate combination, only allowed if no overlap. -/
def Merge (x y z : Row I) : Prop := ∀ i, (x i).val + (y i).val = (z i).val

lemma Merge.add {x y z : Row I} (h : Merge x y z) : x + y = z := by
  ext i
  simpa using congrArg (Nat.cast (R := Bit)) (h i)

lemma Merge.hammingWeight_add [Fintype I] {x y z : Row I} (h : Merge x y z) :
    hammingWeight x + hammingWeight y = hammingWeight z := by simp [hammingWeight, ← Finset.sum_add_distrib, h _]

lemma Merge.flip {x y z : Row I} (h : Merge x y z) : Merge y x z :=
  fun i => by rw [add_comm,h]

lemma Merge.no_touch {x y z : Row I} (h : Merge x y z) (i : I) :
    x i = 0 ∨ y i = 0 := by
  have hi := h i
  generalize x i = a, y i = b, z i = c at *
  revert a b c
  decide

section

variable [Fintype I] [LinearOrder I]

def putSign (z x y : Row I) : ℂ := if Merge x y z then sign (cross x y) else 0

def wedge (u v : Row I → ℂ) (z : Row I) :=
  ∑ x, ∑ y, u x * v y * putSign z x y

def First (u : Row I → ℂ) : Prop := ∀ x, u x ≠ 0 → hammingWeight x = 1

lemma sign_flip {x y z : Row I} (h : Merge x y z) (hx : hammingWeight x = 1) (hy : hammingWeight y = 1) :
    sign (cross y x) = -sign (cross x y) := by
  rw [cross_swap, Finset.sum_eq_zero (fun i _ => mul_eq_zero.mpr (h.no_touch i)),
    add_zero, ← cast_hammingWeight, ← cast_hammingWeight, hx,hy]
  simp [sign_add]

lemma wedge_flip {u v : Row I → ℂ} (hu : First u) (hv : First v) (z) :
    wedge v u z = -wedge u v z := by
  unfold wedge
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hu' : u x = 0
  · simp [hu']
  by_cases hv' : v y = 0
  · simp [hv']
  by_cases h : Merge x y z
  · rw [putSign, putSign, ite_eq_left h.flip, ite_eq_left h, sign_flip h (hu x hu') (hv y hv')]
    ring
  · simp [putSign,h,show ¬Merge y x z from fun g => h g.flip]

lemma wedge_add_left (u u' v : Row I → ℂ) :
    wedge (u+u') v = wedge u v + wedge u' v := by
  ext; simp [wedge,add_mul,Finset.sum_add_distrib]

lemma wedge_add_right (v u u' : Row I → ℂ) :
    wedge v (u+u') = wedge v u + wedge v u' := by
  ext; simp [wedge,mul_add,add_mul,Finset.sum_add_distrib]

lemma wedge_sub_left (u u' v : Row I → ℂ) :
    wedge (u-u') v = wedge u v - wedge u' v := by
  ext; simp [wedge,sub_mul,Finset.sum_sub_distrib]

omit [LinearOrder I] in
lemma first_wave (A : Finset I) : First (wave A) :=
  fun _ hx => (wave_iff.mp hx).hammingWeight_eq

lemma wedge_self_wave (V : Finset I) : wedge (wave V) (wave V) = 0 := by
  ext z
  have h := wedge_flip (first_wave V) (first_wave V) z
  rw [Pi.zero_apply]
  linear_combination h / 2

omit [Fintype I] in
lemma single_union (A B : Finset I) (x : Row I) :
    Single (A ∪ B) x ↔ Single A x ∨ Single B x := by
  simp [Single, or_and_right, exists_or]

omit [LinearOrder I] [Fintype I] in
lemma Single.not_other {A B : Finset I} {x} (hx : Single A x) (hd : Disjoint A B) :
    ¬Single B x := by
  obtain ⟨i,hi,rfl⟩ := hx
  simpa using (Finset.disjoint_left.mp hd hi)

omit [Fintype I] in
lemma wave_union {A B : Finset I} (h : Disjoint A B) :
    wave (A ∪ B) = wave A + wave B := by
  ext x
  by_cases hx : Single A x
  · simp [wave,single_union,hx,hx.not_other h]
  · simp [wave,single_union,hx]

lemma wedge_shear {A V B : Finset I} (hAB : Disjoint A B) (hVB : Disjoint V B) :
    wedge (wave A - wave V) (wave (V ∪ B)) =
      wedge (wave (A ∪ B)) (wave V) + wedge (wave A) (wave B) := by
  rw [wave_union hVB, wave_union hAB, wedge_sub_left, wedge_add_right, wedge_add_right,
    wedge_self_wave, zero_add, wedge_add_left]
  ext z
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [wedge_flip (first_wave B) (first_wave V)]
  ring

def count (V : Finset I) (x : Row I) : ℕ := ∑ i ∈ V, (x i).val

omit [Fintype I] in
lemma count_blade (V : Finset I) (i : I) : count V (blade i) = if i ∈ V then 1 else 0 := by
  by_cases h : i ∈ V
  · rw [ite_eq_left h, count, Finset.sum_eq_single_of_mem i h]
    · simp
    · intro j _ hj; simp [blade_other hj]
  · simp [count, blade, apply_ite, h]

omit [Fintype I] in
lemma signed_wave {A V : Finset I} (h : Disjoint A V) (x) :
    (wave A - wave V) x = sign (count V x) * wave (A ∪ V) x := by
  by_cases hx : Single (A ∪ V) x
  · obtain ⟨i,hi,rfl⟩ := hx
    rcases Finset.mem_union.mp hi with ha|hv
    · simp [wave,ha,count_blade,Finset.disjoint_left.mp h ha]
    · simp [wave,hv,count_blade,Finset.disjoint_left.mp h.symm hv]
  · have h' := not_or.mp (mt (single_union A V x).mpr hx)
    simp [wave,hx,h'.1,h'.2]

lemma first_signed {A V : Finset I} (h : Disjoint A V) : First (wave A - wave V) := by
  intro x hx
  rw [signed_wave h, mul_ne_zero_iff] at hx
  exact first_wave _ _ hx.2

def mark (V : Finset I) (Z : Sheet I n) : ℕ := ∑ i ∈ V, hammingWeight (Z i)

omit [LinearOrder I] [Fintype I] in
lemma mark_eq (V : Finset I) (Z : Sheet I n) :
    mark V Z = ∑ a, count V (row Z a) := Finset.sum_comm

lemma signed_twist {A V : Finset I} (h : Disjoint A V) (X : Sheet I n) :
    twist n (wave A - wave V) X = sign (mark V X) * twist n (wave (A ∪ V)) X := by
  simp_rw [twist, signed_wave h, Finset.prod_mul_distrib, mark_eq, Nat.cast_sum, sign_sum]
  ring

lemma count_of_wedge {A B : Finset I} {z} (h : wedge (wave A) (wave B) z ≠ 0) (V : Finset I) :
    ∃ i ∈ A, ∃ j ∈ B, count V z = (if i ∈ V then 1 else 0) + (if j ∈ V then 1 else 0) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [mul_ne_zero_iff, mul_ne_zero_iff, wave_iff, wave_iff] at hy
  rcases hy with ⟨⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,hs⟩
  have m : Merge (blade i) (blade j) z := by by_contra hm; exact hs (ite_eq_right hm)
  refine ⟨i,hi,j,hj,?_⟩
  rw [← count_blade, ← count_blade, count, count, count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => (m k).symm

lemma twist_face_aux (V : Finset I) (u v : Row I → ℂ)
    (hu : ∀ x, u x ≠ 0 → count V x = 1)
    (hv : ∀ x, v x ≠ 0 → count V x = 0) (Z : Sheet I n) :
    (twist n (u+v) Z ≠ 0 → mark V Z ≤ n) ∧
    twist n u Z = if mark V Z = n then twist n (u+v) Z else 0 := by
  by_cases hall : ∀ a, count V (row Z a) = 1
  · have hm : mark V Z = n := by simp [mark_eq, hall]
    have e (a) : v (row Z a) = 0 := by
      by_contra h; simpa [hall] using hv _ h
    simp [twist, hm, e]
  obtain ⟨b,hb⟩ := not_forall.mp hall
  have hz : twist n u Z = 0 := by
    by_contra hz
    exact hb (hu _ ((twist_iff ..).mp hz b))
  by_cases hx : twist n (u+v) Z = 0
  · simp [hz,hx]
  have hn (a) : count V (row Z a) ≤ 1 := by
    by_cases h : u (row Z a) = 0
    · rw [hv]
      · norm_num
      · simpa [h] using (twist_iff ..).mp hx a
    · exact (hu _ h).le
  have hlt : mark V Z < n := by
    calc
      _ = _ := mark_eq ..
      _ < ∑ _ : Fin n, 1 := Finset.sum_lt_sum (fun _ _ => hn _) ⟨b, by simp, (hn b).lt_of_ne hb⟩
      _ = _ := by simp
  exact ⟨fun _ => hlt.le, by rw [hz, ite_eq_right hlt.ne]⟩

lemma shear_face {A V B : Finset I} (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (Z : Sheet I n) :
    let W := wedge (wave A - wave V) (wave (V ∪ B))
    (twist n W Z ≠ 0 → mark V Z ≤ n) ∧
    twist n (wedge (wave (A ∪ B)) (wave V)) Z =
      if mark V Z = n then twist n W Z else 0 := by
  rw [wedge_shear hAB hBV.symm]
  apply twist_face_aux
  · intro x hx
    obtain ⟨i,hi,j,hj,e⟩ := count_of_wedge hx V
    have d : Disjoint (A ∪ B) V := Finset.disjoint_union_left.mpr ⟨hAV,hBV⟩
    rw [e, ite_eq_left hj, ite_eq_right (Finset.disjoint_left.mp d hi), zero_add]
  · intro x hx
    obtain ⟨i,hi,j,hj,e⟩ := count_of_wedge hx V
    rw [e, ite_eq_right (Finset.disjoint_left.mp hAV hi), ite_eq_right (Finset.disjoint_left.mp hBV hj)]

/-! ### The merger kernel -/

def fuse (X Y Z : Sheet I n) : ℂ :=
  ∏ i, if Merge (X i) (Y i) (Z i) then sign (cross (X i) (Y i)) else 0

omit [LinearOrder I] in
lemma fuse_iff (X Y Z : Sheet I n) :
    fuse X Y Z ≠ 0 ↔ ∀ i, Merge (X i) (Y i) (Z i) := by
  simp [fuse,Finset.prod_eq_zero_iff]

omit [LinearOrder I] in
lemma fuse_sign {X Y Z : Sheet I n} (m : ∀ i, Merge (X i) (Y i) (Z i)) :
    fuse X Y Z = sign (∑ i, cross (X i) (Y i)) := by simp [fuse,m,sign_sum]

def phaseBit (p q : Row I) := cross p q

def phased (u v : Row I → ℂ) (P : Sheet I n × Sheet I n) :=
  sign (cross (1 : Col n) 1 +
      phaseBit (fun i => parity (P.1 i)) (fun i => parity (P.2 i))) *
    (twist n u P.1 * twist n v P.2)

lemma phased_iff (u v : Row I → ℂ) (X Y : Sheet I n) :
    phased u v (X,Y) ≠ 0 ↔ twist n u X ≠ 0 ∧ twist n v Y ≠ 0 := by
  rw [phased, mul_ne_zero_iff, and_iff_right (sign_ne_zero _), mul_ne_zero_iff]

omit [LinearOrder I] in
lemma First.sum_eq {u : Row I → ℂ} (hu : First u) {X : Sheet I n}
    (hx : ∏ a, u (row X a) ≠ 0) : ∑ i, X i = 1 := by
  refine Active.sum_eq (A := Finset.univ) (fun a => single_mk (hu _ ?_) (by simp))
  exact Finset.prod_ne_zero_iff.mp hx _ (Finset.mem_univ a)

lemma phased_mul_fuse {u v : Row I → ℂ} (hu : First u) (hv : First v)
    (X Y Z : Sheet I n) :
    sign (braid Z) * (∏ a, u (row X a) * v (row Y a) * putSign (row Z a) (row X a) (row Y a))
      = phased u v (X,Y) * fuse X Y Z := by
  simp only [Finset.prod_mul_distrib, phased, twist]
  by_cases hx : ∏ a, u (row X a) = 0
  · simp [hx]
  by_cases hy : ∏ a, v (row Y a) = 0
  · simp [hy]
  by_cases hm : ∀ a, Merge (row X a) (row Y a) (row Z a)
  · have he : ∀ i, Merge (X i) (Y i) (Z i) := fun i a => hm a i
    have e : X + Y = Z := funext (fun i => (he i).add)
    have h := braid_add X Y
    rw [hu.sum_eq hx, hv.sum_eq hy, e] at h
    simp only [putSign, hm, ↓reduceIte, ← sign_sum, fuse_sign he]
    rw [mul_left_comm, ← sign_add, h]
    simp only [sign_add, phaseBit]
    ring
  · have hf : fuse X Y Z = 0 := by
      by_contra hf
      exact hm (fun a i => (fuse_iff ..).mp hf i a)
    obtain ⟨a,ha⟩ := not_forall.mp hm
    rw [hf, Finset.prod_eq_zero (f := fun a => putSign (row Z a) (row X a) (row Y a))
      (Finset.mem_univ a) (ite_eq_right ha)]
    ring

lemma prod_sum_sheet (f : Fin n → Row I → ℂ) :
    (∏ a, ∑ x, f a x) = ∑ X : Sheet I n, ∏ a, f a (row X a) :=
  (Fintype.prod_sum f).trans ((Equiv.piComm (fun _ : I => fun _ : Fin n => Bit)).sum_comp
    (fun x => ∏ a, f a (x a))).symm

lemma twist_wedge {u v : Row I → ℂ} (hu : First u) (hv : First v) (Z : Sheet I n) :
    twist n (wedge u v) Z = ∑ P, phased u v P * fuse P.1 P.2 Z := by
  rw [Fintype.sum_prod_type]
  unfold twist wedge
  simp_rw [prod_sum_sheet, Finset.mul_sum, phased_mul_fuse hu hv]

def unzip (A : Finset I) (Z : Sheet I n) := (mask A Z, mask Aᶜ Z)

lemma unzip_merge (A : Finset I) (Z : Sheet I n) (i) :
    Merge ((unzip A Z).1 i) ((unzip A Z).2 i) (Z i) := by
  intro a
  by_cases h : i ∈ A <;> simp [unzip,mask,h]

lemma fuse_unzip (A : Finset I) (Z : Sheet I n) :
    fuse (unzip A Z).1 (unzip A Z).2 Z = 1 := by
  rw [fuse_sign (unzip_merge A Z), Finset.sum_eq_zero, sign_zero]
  intro i _
  by_cases h : i ∈ A <;> simp [unzip,mask,h]

lemma unzip_sum {A V : Finset I} (hd : Disjoint A V) {X Y : Sheet I n}
    (hx : Active A X) (hy : Active V Y) :
    unzip A (X+Y) = (X,Y) := by
  ext i a <;> by_cases h : i ∈ A
  all_goals first
    | simp [unzip,mask,h,hx.off h]
    | simp [unzip,mask,h,hy.off (Finset.disjoint_left.mp hd h)]

lemma unzip_phased {A V : Finset I} (hd : Disjoint A V) {X Y : Sheet I n}
    (h : phased (wave A) (wave V) (X,Y) ≠ 0) : unzip A (X+Y) = (X,Y) :=
  unzip_sum hd ((twist_wave_iff ..).mp ((phased_iff ..).mp h).1)
    ((twist_wave_iff ..).mp ((phased_iff ..).mp h).2)

lemma twist_unzip {A V : Finset I} (hd : Disjoint A V) (Z : Sheet I n) :
    twist n (wedge (wave A) (wave V)) Z =
      phased (wave A) (wave V) (unzip A Z) := by
  rw [twist_wedge (first_wave _) (first_wave _), Finset.sum_eq_single (unzip A Z),
    fuse_unzip, mul_one]
  · rintro ⟨X,Y⟩ _ hne
    by_contra h
    rw [← Ne.eq_def, mul_ne_zero_iff, fuse_iff] at h
    have e : X + Y = Z := funext fun i => (h.2 i).add
    exact hne (by rw [← e, unzip_phased hd h.1])
  · simp

lemma twist_push {A V : Finset I} (hd : Disjoint A V) (P : Sheet I n × Sheet I n) :
    phased (wave A) (wave V) P =
      ∑ Z, twist n (wedge (wave A) (wave V)) Z *
        (if unzip A Z = P then 1 else (0:ℂ)) := by
  obtain ⟨X,Y⟩ := P
  rw [Finset.sum_eq_single (X+Y)]
  · split
    · rename_i e
      rw [mul_one, twist_unzip hd, e]
    · rename_i h
      rw [mul_zero]
      by_contra he
      exact h (unzip_phased hd he)
  · intro Z _ h
    rw [ite_eq_right, mul_zero]
    intro e
    have m := unzip_merge A Z
    rw [e] at m
    exact h (funext fun i => (m i).add.symm)
  · simp

lemma wedge_disjoint_ne_zero {A V : Finset I} (hd : Disjoint A V)
    (hA : A.Nonempty) (hV : V.Nonempty) (n : ℕ) :
    twist n (wedge (wave A) (wave V)) ≠ 0 := by
  obtain ⟨X,hX⟩ := Function.ne_iff.mp (twist_ne_zero n (wave_ne_zero hA))
  obtain ⟨Y,hY⟩ := Function.ne_iff.mp (twist_ne_zero n (wave_ne_zero hV))
  have hp := (phased_iff ..).mpr ⟨hX,hY⟩
  exact Function.ne_iff.mpr ⟨X+Y, by rw [twist_unzip hd, unzip_phased hd hp]; exact hp⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
