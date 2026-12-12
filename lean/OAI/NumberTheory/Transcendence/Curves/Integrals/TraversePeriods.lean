module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Intertwine
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Traverse
public import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

/-!
# Tangential line paths give curve periods

In fact holonomies can be recovered using **loops**, ordinary paths, Tate
and logarithms, by comparing a tangential inertia element to its conjugate
which belongs to the ordinary loop space.
-/

public section

namespace OAI.NumberTheory.Transcendence.Curves

open Series

variable {α : Type} [Finite α]
  {p : α ↪ ℂ} {x y : Endpoint ℂ} {V : Words ℂ α}

namespace IsTraverse

theorem recover (h : IsTraverse p x y V)
    (i) (hx : x.1 = p i) (hy : y.1 ∈ poleDomain p)
    (S : Subalgebra ℚ ℂ)
    (ht : tatePeriod ∈ S) (ht' : tatePeriod⁻¹ ∈ S)
    (hv : V [i] ∈ S)
    (hl : ∀ γ : πpath (⟨y.1, hy⟩ : poleDomain p) ⟨y.1, hy⟩, ∀ l,
      poleHolonomy p .top γ l ∈ S) (l) :
    V l ∈ S := by
  let R : Words ℂ α := exp (tatePeriod • X i)
  let t : S := ⟨tatePeriod, ht⟩
  have hR : ∀ w, R w ∈ S := by
    have e : map S.val.toRingHom (exp (t • X i)) = R := by
      rw [map_exp, map_smul_coeff, map_X]
      rfl
    intro w
    rw [← e, map_apply]
    exact Subtype.property _
  obtain ⟨γ, hγ⟩ := (ordinary_iff hy hy).mp
    ((h.mul (inertia p x i hx)).mul h.inverse)
  refine recover_ring (i := i) S ?_ ?_ (hl γ) hR ?_ l (by simp) ?_
  · rw [hγ, mul_assoc (V*_),
      Ring.inverse_mul_cancel _ h.unit, mul_one]
  · simp [poleHolonomy, R]
  · classical
    exact ⟨_, ht', by simp [R, X_apply, tatePeriod_ne_zero]⟩
  · intro n _
    have hm : (n.factorial : ℂ)⁻¹ ∈ S := by
      simpa using S.algebraMap_mem (n.factorial : ℚ)⁻¹
    have he := mul_mem hm (pow_mem hv n)
    rw [← h.shuffle.factorial_mul_replicate i n,
      inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero)] at he
    exact he

private theorem gap_mem (hx : x.1 ∈ qbar) (hx' : (x.2 : ℂ) ∈ qbar)
    {a : ℂ} (ha : a ∈ qbar) : x.gap a ∈ qbar := by
  rw [Endpoint.gap]
  split
  · exact hx'
  · exact sub_mem hx ha

variable [CurveTopo] [IteratedComparison]

private theorem mem_periodField' (h : IsTraverse p x y V)
    (hp : ∀ i, p i ∈ qbar)
    (hx : x.1 ∈ qbar) (hx' : (x.2 : ℂ) ∈ qbar)
    (hy : y.1 ∈ qbar) (hy' : (y.2 : ℂ) ∈ qbar)
    (hyo : y.1 ∈ poleDomain p) (l) :
    V l ∈ periodField := by
  by_cases hxo : x.1 ∈ poleDomain p
  · obtain ⟨γ, rfl⟩ := (ordinary_iff hxo hyo).mp h
    exact poleHolonomy_period hp hx hy γ l
  obtain ⟨i, hi⟩ := (not_not.mp hxo : x.1 ∈ Set.range p)
  have ht : tatePeriod ∈ periodField :=
    log_mem_periodField (by rw [tatePeriod, Complex.exp_two_pi_mul_I]; exact one_mem _)
  refine recover h i hi.symm hyo (periodField.restrictScalars ℚ).toSubalgebra
    ht (show _ ∈ periodField from inv_mem ht) ?_ (poleHolonomy_period hp hy hy) l
  apply log_mem_periodField
  rw [h.exp_single i]
  exact div_mem (gap_mem hy hy' (hp i)) (gap_mem hx hx' (hp i))

theorem mem_periodField (h : IsTraverse p x y V)
    (hp : ∀ i, p i ∈ qbar)
    (hx : x.1 ∈ qbar) (hx' : (x.2 : ℂ) ∈ qbar)
    (hy : y.1 ∈ qbar) (hy' : (y.2 : ℂ) ∈ qbar) (l) :
    V l ∈ periodField := by
  have hi : (qbar : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  obtain ⟨z, hz, hzo⟩ := (hi.sdiff (Set.finite_range p)).nonempty
  obtain ⟨W, hW⟩ := exists_traverse p y (z, 1)
  have hWV := (hW.mul h).mem_periodField' hp hx hx' hz (one_mem _) hzo
  have hW' := hW.mem_periodField' hp hy hy' hz (one_mem _) hzo
  rw [show V = Series.antipode W * (W * V) by rw [← mul_assoc, hW.shuffle.antipode_mul, one_mul]]
  exact mul_mem_coeff periodField
    (fun w => by rw [antipode_apply]; exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (hW' _)) hWV l

end IsTraverse

variable [CurveTopo] [IteratedComparison]

theorem PathRat.mem_periodField {n : ℕ} {v : TWords ℂ α n} (h : v ∈ PathRat p x y n)
    (hp : ∀ i, p i ∈ qbar)
    (hx : x.1 ∈ qbar) (hx' : (x.2 : ℂ) ∈ qbar)
    (hy : y.1 ∈ qbar) (hy' : (y.2 : ℂ) ∈ qbar) (w : Word α n) :
    v w ∈ periodField := by
  refine PathRat.induction ?_ ?_ ?_ ?_ h
  · intro V hV
    rw [trunc_apply _ _ w.isLe]
    exact hV.mem_periodField hp hx hx' hy hy' _
  · simp
  · intro _ _ ha hb; rw [Series.add_apply]; exact add_mem ha hb
  · intro r _ ha; rw [Series.smul_apply]; exact (periodField.restrictScalars ℚ).toSubmodule.smul_mem _ ha

theorem pathMatrix_period [DecidableEq α] [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ)
    (hp : ∀ i, p i ∈ qbar)
    (hx : x.1 ∈ qbar) (hx' : (x.2 : ℂ) ∈ qbar)
    (hy : y.1 ∈ qbar) (hy' : (y.2 : ℂ) ∈ qbar) (n) (v w) :
    (pathMatrix p x y n).P v w ∈ periodField := by
  rw [← wordColumn_coeff]
  exact PathRat.mem_periodField ((pathMatrix_spec p x y n).column_mem _) hp hx hx' hy hy' v

end OAI.NumberTheory.Transcendence.Curves
