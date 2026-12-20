module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Comparing valuations on a coordinate ring

We represent faithful valuations of a coordinate ring `A` by their extensions
to the whole function field `K`. Between such extensions the pointwise order
reduces to equality. We use instead `v.LeOn A w`, the pointwise order on `A`.

For example, to prove `v (x * y) ≤ w (x * y)` from a comparison `h`, one may
write `exact h (A.mul_mem hx hy)`. For `v.value` rather than `v`, use
`exact h.value_le ...`.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.RingTheory.LogValuation

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Compare valuations pointwise on a subalgebra. -/
def LeOn (v : LogValuation K Γ) (A : Subalgebra k K) (w : LogValuation K Γ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → v x ≤ w x

variable {A B : Subalgebra k K} {u v w : LogValuation K Γ} {x y : K}

theorem leOn_iff_comap_le :
    v.LeOn A w ↔ v.comap (algebraMap A K) ≤ w.comap (algebraMap A K) :=
  ⟨fun h x => h x.property, fun h x hx => h ⟨x, hx⟩⟩

theorem leOn_iff_value_le :
    v.LeOn A w ↔ ∀ ⦃x⦄, x ∈ A → v.value x ≤ w.value x := by
  unfold LeOn
  apply forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  rw [v.eq_value hx, w.eq_value hx, WithBot.coe_le_coe]

namespace LeOn

theorem value_le (h : v.LeOn A w) (hx : x ∈ A) : v.value x ≤ w.value x :=
  leOn_iff_value_le.mp h hx

theorem of_value_le (h : ∀ ⦃x⦄, x ∈ A → v.value x ≤ w.value x) : v.LeOn A w :=
  leOn_iff_value_le.mpr h

theorem refl : v.LeOn A v :=
  fun _ _ => le_rfl

theorem mono (h : v.LeOn A w) (hs : B ≤ A) : v.LeOn B w :=
  fun _ hx => h (hs hx)

theorem trans (h : u.LeOn A v) (h' : v.LeOn A w) : u.LeOn A w :=
  fun _ hx => (h hx).trans (h' hx)

theorem sandwich (h : u.LeOn A v) (h' : v.LeOn A w) (hx : x ∈ A)
    (heq : u x = w x) :
    u x = v x ∧ v x = w x :=
  ⟨(h hx).antisymm ((h' hx).trans_eq heq.symm),
    (h' hx).antisymm (heq.symm.le.trans (h hx))⟩

theorem antisymm [IsFractionRing A K] (h : v.LeOn A w) (h' : w.LeOn A v) : v = w := by
  ext x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
  have hb' : (b : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hb
  change v ((a : K) / b) = w ((a : K) / b)
  rw [v.map_div _ hb', w.map_div _ hb', (h a.property).antisymm (h' a.property),
    (h.value_le b.property).antisymm (h'.value_le b.property)]

section functorial
variable {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
variable {k' K' : Type*} [Field k'] [Field K'] [Algebra k' K'] {A' : Subalgebra k' K'}

theorem map (h : v.LeOn A w) (f : Γ →+o Δ) : (v.map f).LeOn A (w.map f) :=
  fun _ hx => (OrderHomClass.monotone f).withBot_map (h hx)

theorem comap (h : v.LeOn A w) (f : K' →+* K) (hf : ∀ ⦃x⦄, x ∈ A' → f x ∈ A) :
    (v.comap f).LeOn A' (w.comap f) :=
  fun _ hx => h (hf hx)

end functorial

/-! ## Elements of exact weight -/

theorem le_of_mul_mem (h : v.LeOn A w) (hxy : x * y ∈ A)
    (hy : v y = w y) (hy0 : y ≠ 0) :
    v x ≤ w x := by
  have hle := h hxy
  rw [v.map_mul, w.map_mul, hy] at hle
  exact WithBot.le_of_add_le_add_right (w.ne_bot hy0) hle

theorem eq_of_mul (h : v.LeOn A w) (hx : x ∈ A) (hy : y ∈ A) (hy0 : y ≠ 0)
    (heq : v (x * y) = w (x * y)) :
    v x = w x := by
  refine (h hx).antisymm ?_
  rw [v.map_mul, w.map_mul] at heq
  have : w x + v y ≤ v x + v y := (add_le_add le_rfl (h hy)).trans_eq heq.symm
  exact WithBot.le_of_add_le_add_right (v.ne_bot hy0) this

theorem prod_eq_iff (h : v.LeOn A w) {ι : Type*} {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, f i ∈ A) (hne : ∀ i ∈ s, f i ≠ 0) :
    v (∏ i ∈ s, f i) = w (∏ i ∈ s, f i) ↔ ∀ i ∈ s, v (f i) = w (f i) := by
  constructor
  · intro heq i hi
    classical
    rw [← Finset.mul_prod_erase _ _ hi] at heq
    exact h.eq_of_mul (hf i hi) (A.prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj))
      (Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_of_mem_erase hj)) heq
  · intro hall
    rw [v.map_prod, w.map_prod]
    exact Finset.sum_congr rfl hall

theorem eq_of_inv_mem (h : v.LeOn A w) (hx : x ∈ A) (hx' : x⁻¹ ∈ A) : v x = w x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  apply h.eq_of_mul hx hx' (inv_ne_zero hx0)
  simp [hx0]

protected theorem algebraMap (h : v.LeOn A w) (a : k) :
    v (algebraMap k K a) = w (algebraMap k K a) := by
  apply h.eq_of_inv_mem (A.algebraMap_mem a)
  rw [← map_inv₀]
  exact A.algebraMap_mem _

theorem trivial_iff (h : v.LeOn A w) : v.Trivial k ↔ w.Trivial k :=
  ⟨fun _ => ⟨fun a ha => (h.algebraMap a).symm.trans (v.trivial ha)⟩,
   fun _ => ⟨fun a ha => (h.algebraMap a).trans (w.trivial ha)⟩⟩

theorem trivial (h : v.LeOn A w) (hv : v.Trivial k) : w.Trivial k :=
  h.trivial_iff.mp hv

end LeOn

theorem ext_of_frac (A : Subalgebra k K) [IsFractionRing A K]
    (h : ∀ ⦃x⦄, x ∈ A → v x = w x) :
    v = w :=
  LeOn.antisymm (A := A) (fun _ hx => (h hx).le) fun _ hx => (h hx).ge

end OAI.RingTheory.LogValuation
