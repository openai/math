module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cube
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Oriented cubes

Sign convention: deleting i from a has sign (-1)^(number of j<i in a).
This convention identifies axis splitting with a mapping cone,
after twisting the upper face (vertices containing i) by the
same signs.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite
namespace OAI.NumberTheory.Transcendence.Cube

variable {ι : Type}


instance [DecidableEq ι] : DecidableEq (Cube ι) := fun a b ↦
  decidable_of_iff (a.unop = b.unop) unop_injective.eq_iff

variable [LinearOrder ι]

def erase (a : Cube ι) (i : ι) : Cube ι := op (a.unop.erase i)

theorem erase_subset (a : Cube ι) (i : ι) : (erase a i).unop ⊆ a.unop :=
  Finset.erase_subset ..

theorem erase_comm (a : Cube ι) (i j : ι) : erase (erase a i) j = erase (erase a j) i :=
  congrArg op (Finset.erase_right_comm ..)

/-- Sign assigned to vertex i in the alternating boundary. -/
def sign (a : Cube ι) (i : ι) : ℤ := (-1)^((a.unop.filter (· < i)).card)

@[simp] theorem sign_sq (a : Cube ι) (i : ι) : sign a i * sign a i = 1 := by
  unfold sign
  rw [← mul_pow]; simp

theorem sign_erase {a : Cube ι} {j : ι} (hj : j ∈ a.unop) (i : ι) :
    sign (erase a j) i = if j < i then -sign a i else sign a i := by
  unfold sign
  have eq : Finset.cons j (erase a j).unop (Finset.notMem_erase _ _) = a.unop :=
    (Finset.cons_eq_insert ..).trans (Finset.insert_erase hj)
  erw [← eq, Finset.filter_cons]
  split
  · rw [Finset.card_cons, pow_succ, mul_neg_one, neg_neg]
  · rfl

theorem sign_swap {a : Cube ι} {i j : ι} (hi : i ∈ a.unop) (hj : j ∈ a.unop) (ne : i ≠ j) :
    sign a i * sign (erase a i) j = -(sign a j * sign (erase a j) i) := by
  rw [sign_erase hi, sign_erase hj]
  rcases ne.lt_or_gt with h | h <;> simp [h, h.not_gt, mul_comm]

/-- Boundary coefficient. -/
def δ (a b : Cube ι) : ℤ :=
  ∑ i ∈ a.unop, if erase a i = b then sign a i else 0

@[simp] theorem δ_empty (a : Cube ι) : δ empty a = 0 := by simp [δ, empty]

theorem δ_erase {a : Cube ι} {i : ι} (hi : i ∈ a.unop) : δ a (erase a i) = sign a i := by
  unfold δ
  rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left rfl]
  exact fun j hj ne ↦ ite_eq_right (fun e ↦ ne (a.unop.erase_injOn hj hi (congrArg unop e)))

theorem δ_support {a b : Cube ι} (h : δ a b ≠ 0) : ∃ i ∈ a.unop, erase a i = b := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,hi, of_not_not (fun n ↦ hn (ite_eq_right n))⟩

theorem subset_of_δ {a b : Cube ι} (h : δ a b ≠ 0) : b.unop ⊆ a.unop := by
  obtain ⟨i,_,rfl⟩ := δ_support h
  exact erase_subset _ _

theorem card_of_δ {a b : Cube ι} (h : δ a b ≠ 0) : a.unop.card = b.unop.card + 1 := by
  obtain ⟨i,hi,rfl⟩ := δ_support h
  exact (Finset.card_erase_add_one hi).symm

@[simp] theorem δ_one (i : ι) : δ (one i) empty = 1 := by
  simp [δ, Finset.filter_singleton, empty, sign, erase]

theorem sum_δ_mul [Fintype ι] (a : Cube ι) (f : Cube ι → ℤ) :
    ∑ b, δ a b * f b = ∑ i ∈ a.unop, sign a i * f (erase a i) := by
  unfold δ
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem δδ [Fintype ι] (a c : Cube ι) : ∑ b, δ a b * δ b c = 0 := by
  rw [sum_δ_mul]
  unfold δ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ ↦ ⟨x.2,x.1⟩) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
    dsimp only
    rw [erase_comm]
    split
    · rw [sign_swap hi hj' ne.symm, neg_add_cancel]
    · simp
  · intro x hx _ e
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hx).2).1 (congrArg Sigma.fst e)
  · intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj', Finset.mem_erase.mpr ⟨ne.symm, hi⟩⟩

/-! ## Splitting off one axis -/

variable {i : ι}

theorem erase_lower (a : Cube (Rest i)) (j : Rest i) :
    erase ((lower i).obj a) j.1 = (lower i).obj (erase a j) :=
  congrArg op (Finset.map_erase (Function.Embedding.subtype _) _ j).symm

theorem sign_lower (a : Cube (Rest i)) (j : Rest i) :
    sign ((lower i).obj a) j.1 = sign a j := by
  unfold sign
  dsimp [lower]
  rw [Finset.filter_map, Finset.card_map]; rfl

omit [LinearOrder ι] in
theorem sum_lower (a : Cube (Rest i)) (f : ι → ℤ) :
    ∑ j ∈ ((lower i).obj a).unop, f j = ∑ j ∈ a.unop, f j.1 :=
  Finset.sum_map ..

theorem erase_hinge (a : Cube (Rest i)) :
    erase ((upper i).obj a) i = (lower i).obj a :=
  congrArg op (Finset.erase_cons (lower_missing a))

theorem erase_upper (a : Cube (Rest i)) (j : Rest i) :
    erase ((upper i).obj a) j.1 = (upper i).obj (erase a j) := by
  refine congrArg op ((Finset.erase_cons_of_ne (lower_missing a) j.2.symm).trans ?_)
  congr 1
  exact congrArg unop (erase_lower a j)

omit [LinearOrder ι] in
theorem sum_upper (a : Cube (Rest i)) (f : ι → ℤ) :
    ∑ j ∈ ((upper i).obj a).unop, f j = f i + ∑ j ∈ a.unop, f j.1 := by
  exact (Finset.sum_cons (lower_missing a)).trans (congrArg (f i + ·) (sum_lower a f))

omit [LinearOrder ι] in
theorem upper_ne_lower (a b : Cube (Rest i)) : (upper i).obj a ≠ (lower i).obj b :=
  fun e ↦ lower_missing b (e ▸ upper_here a)

/-- Sign twist for the upper cube. -/
def twist (a : Cube (Rest i)) : ℤ := sign ((upper i).obj a) i

@[simp] theorem twist_sq (a : Cube (Rest i)) : twist a * twist a = 1 := sign_sq ..

theorem δ_lower (a b : Cube (Rest i)) :
    δ ((lower i).obj a) ((lower i).obj b) = δ a b := by
  unfold δ
  rw [sum_lower]
  simp_rw [erase_lower, (lower_injective i).eq_iff, sign_lower]
  congr 1

theorem δ_lower_upper (a b : Cube (Rest i)) :
    δ ((lower i).obj a) ((upper i).obj b) = 0 :=
  of_not_not fun n ↦ lower_missing a (subset_of_δ n (upper_here b))

theorem δ_upper_lower (a b : Cube (Rest i)) :
    δ ((upper i).obj a) ((lower i).obj b) = if a = b then twist a else 0 := by
  unfold δ
  rw [sum_upper, erase_hinge]
  simp [erase_upper, upper_ne_lower, (lower_injective i).eq_iff, twist]

theorem δ_upper_mul (a b : Cube (Rest i)) :
    δ ((upper i).obj a) ((upper i).obj b) * twist b = twist a * (-δ a b) := by
  unfold δ
  rw [sum_upper, erase_hinge, ite_eq_right (upper_ne_lower _ _).symm, zero_add,
    Finset.sum_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  simp only [erase_upper, (upper_injective i).eq_iff]
  by_cases e : erase a j = b
  · rw [ite_eq_left e, ite_eq_left e]
    subst b
    have h := sign_swap ((upper_mem j a).mpr hj) (upper_here a) j.2
    rw [erase_upper, erase_hinge, sign_lower] at h
    exact h
  · simp [e]

theorem twist_mul_δ_upper (a b : Cube (Rest i)) :
    twist a * δ ((upper i).obj a) ((upper i).obj b) = (-δ a b) * twist b := by
  rw [← mul_one (δ _ _), ← twist_sq b, ← mul_assoc (δ ..), δ_upper_mul,
    ← mul_assoc, ← mul_assoc, twist_sq, one_mul]

end OAI.NumberTheory.Transcendence.Cube
