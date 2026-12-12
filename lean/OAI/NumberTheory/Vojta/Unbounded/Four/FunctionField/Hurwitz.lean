module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Fiber
import OAI.NumberTheory.ABC.Curve.Hurwitz.AffineBound
import Mathlib.RingTheory.DedekindDomain.Factorization

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open Module Filter

variable {F : Type} [Field F] [Algebra K F] {x : F}

private theorem space_inf (D E : Divisor F) :
    space (D ⊓ E) = space D ⊓ space E := by
  refine le_antisymm (le_inf (space_mono inf_le_left) (space_mono inf_le_right))
    (fun z ⟨h, h'⟩ => ?_)
  by_cases hz : z = 0
  · simp [hz]
  refine (mem_space hz).mpr (fun P => ?_)
  rw [Finsupp.inf_apply]
  have := (mem_space hz).mp h P
  have := (mem_space hz).mp h' P
  omega

variable [IsCurve F] [RiemannRochBounds]

private theorem space_sup_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ n : ℤ, ∀ D E : Divisor F, n ≤ deg (D ⊓ E) →
      space D ⊔ space E = space (D ⊔ E) := by
  obtain ⟨n, h⟩ := rr_high F
  unfold ell at h
  refine ⟨n, fun D E hn =>
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (space_mono le_sup_left) (space_mono le_sup_right)) ?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (space D) (space E)
  rw [← space_inf] at eq
  have hd := congrArg deg (inf_add_sup D E)
  rw [map_add, map_add] at hd
  have := h _ hn
  have := h D (hn.trans (deg_mono inf_le_left))
  have := h E (hn.trans (deg_mono inf_le_right))
  have := h (D ⊔ E) (hn.trans (deg_mono (le_trans inf_le_left le_sup_left)))
  omega

private theorem high (hx : Nonconstant x) (n : ℤ) :
    ∀ᶠ d : ℕ in atTop, n ≤ deg (d • poles x) := by
  filter_upwards [eventually_ge_atTop n.toNat] with d hd
  rw [map_nsmul, deg_poles, nsmul_eq_mul]
  exact le_trans (show n ≤ (d : ℤ) by omega)
    (by exact_mod_cast Nat.le_mul_of_pos_right d hx.fdeg_pos)

private theorem generate (hx : Nonconstant x) :
    ∀ᶠ d : ℕ in atTop, ∀ w ∈ space ((d + 1) • poles x),
      ∃ y ∈ space (d • poles x), ∃ z ∈ space (d • poles x), w = y + x * z := by
  let E := divs x⁻¹
  obtain ⟨n, h⟩ := space_sup_high F
  filter_upwards [high hx (n - deg (0 ⊓ E))] with d hd w hw
  let D := d • poles x
  have hi : D ⊓ (E + D) = (0 ⊓ E) + D := by rw [inf_add, zero_add]
  have hs : D ⊔ (E + D) = (d + 1) • poles x := by
    rw [add_comm d, add_smul, one_smul]
    change _ = (-divs x ⊔ 0) + D
    rw [sup_add, zero_add, sup_comm D, ← divs_inv]
  have hn : n ≤ deg (D ⊓ (E + D)) := by
    rw [hi, map_add, ← sub_le_iff_le_add']
    exact hd
  rw [← hs, ← h _ _ hn] at hw
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨y, hy, u * x⁻¹, (mem_space_divs_add (inv_ne_zero hx.ne_zero)).mp hu,
    by rw [mul_left_comm x, mul_inv_cancel₀ hx.ne_zero, mul_one]⟩

section Chart

open Polynomial

omit [RiemannRochBounds] in
private theorem slim {A : Type} [CommRing A] [IsDedekindDomain A] (nf : ¬ IsField A) :
    OAI.NumberTheory.ABC.Curve.Hurwitz.HasCyclicCotangentSpaces A := by
  intro m hm
  have h : m ^ 2 ≠ 0 := pow_ne_zero _ (Ring.ne_bot_of_isMaximal_of_not_isField hm nf)
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.pow_le_self (by decide)) h
  refine ⟨z, ?_, by rw [sup_comm, hz]⟩
  rw [← hz]
  exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

private def filtration (A : Subalgebra K F) (x : F) (d : ℕ) : Submodule K A :=
  (space (d • poles x)).comap A.toSubmodule.subtype

variable {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]

private theorem space_le (ha : Chart x A) (d : ℕ) :
    space (d • poles x) ≤ A.toSubmodule := by
  intro y hy
  rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _)] at hy
  apply ha.mem_of_reg
  intro P hp
  rw [← poles_apply_eq_zero]
  exact le_antisymm ((hy P).trans (by simp [poles_apply_eq_zero.mpr hp])) (poles_nonneg y P)

private def filtrationEquiv (ha : Chart x A) (d : ℕ) :
    filtration A x d ≃ₗ[K] space (d • poles x) :=
  Submodule.comapSubtypeEquivOfLe (space_le ha d)

private theorem good (hx : Nonconstant x) (ha : Chart x A) [Algebra K[X] A]
    (ht : (OAI.NumberTheory.ABC.Curve.Hurwitz.parameter K A : F) = x) :
    OAI.NumberTheory.ABC.Curve.Hurwitz.DegreeFiltration (filtration A x) (fdeg x) (genus F) where
  positive := hx.fdeg_pos
  mono := fun _ _ hij => Submodule.comap_mono
    (space_mono (nsmul_le_nsmul_left (poles_nonneg _) hij))
  finite d := Module.Finite.equiv (filtrationEquiv ha d).symm
  exhaustive y := by
    let z : F := y
    refine ⟨fdeg z, (mem_space_poles (nsmul_nonneg (poles_nonneg _) _)).mpr ?_⟩
    change poles z ≤ _
    intro P
    rw [Finsupp.smul_apply]
    rcases (show (0 : ℤ) ≤ poles x P from poles_nonneg x P).eq_or_lt with h | h
    · have hp : P.Reg z := ha.le_O (poles_apply_eq_zero.mp h.symm) y.property
      rw [← h, smul_zero, poles_apply_eq_zero.mpr hp]
    · refine (coeff_le_deg (poles_nonneg z) P).trans ?_
      rw [deg_poles, nsmul_eq_mul]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  one := one_mem_space.mpr (nsmul_nonneg (poles_nonneg _) _)
  mul {y z i j} hy hz := by
    change (y : F) * z ∈ space _
    rw [add_smul]
    exact mul_mem_space hy hz
  variable_mem := by
    change (OAI.NumberTheory.ABC.Curve.Hurwitz.parameter K A : F) ∈ space _
    rw [ht, one_smul, mem_space_poles (poles_nonneg _)]
  hilbert := by
    obtain ⟨n, h⟩ := rr_high F
    filter_upwards [high hx n] with d hd
    have he := h _ hd
    rw [map_nsmul, deg_poles, nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ell] at he
    rw [(filtrationEquiv ha d).finrank_eq]
    omega
  generation := by
    filter_upwards [generate hx] with d hd w hw
    obtain ⟨y, hy, z, hz, e⟩ := hd w hw
    refine ⟨⟨y, space_le ha d hy⟩, hy, ⟨z, space_le ha d hz⟩, hz, Subtype.ext ?_⟩
    change (w : F) = y + (_ : F) * z
    rwa [ht]

omit [IsDedekindDomain A] [IsFractionRing A F] in
private theorem reduced (hx : Nonconstant x)
    (full : (fiber x none).ncard = fdeg x) :
    OAI.NumberTheory.ABC.Curve.Hurwitz.ReducedTop (filtration A x) (fdeg x) := by
  refine Eventually.of_forall (fun d y _ hpow => ?_)
  let n := fdeg x
  have hn : 0 < n := hx.fdeg_pos
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  change (y : F) ^ n ∈ space (((d + 1) * n - 1) • poles x) at hpow
  rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow] at hpow
  refine (mem_space_poles (nsmul_nonneg (poles_nonneg _) _)).mpr ?_
  change poles (y : F) ≤ _
  intro P
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hlo : (0 : ℤ) ≤ poles x P := poles_nonneg x P
  have hhi : poles x P ≤ 1 := (hx.ncard_fiber_eq_iff none).mp full P
  have h := hpow P
  rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at h
  rcases (show poles x P = 0 ∨ poles x P = 1 by omega) with e | e
  · rw [e, mul_zero] at h ⊢
    exact nonpos_of_mul_nonpos_right h hn'
  · rw [e, mul_one] at h ⊢
    have hlt : (n : ℤ) * poles (y : F) P < (n : ℤ) * (d + 1) := by
      apply h.trans_lt
      rw [mul_comm (n : ℤ), ← Nat.cast_succ, ← Nat.cast_mul, Nat.cast_lt]
      exact Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hn) (by decide)
    exact Int.lt_add_one_iff.mp ((mul_lt_mul_iff_right₀ hn').mp hlt)

private theorem fibers (ha : Chart x A) [Algebra K[X] A]
    (ht : (OAI.NumberTheory.ABC.Curve.Hurwitz.parameter K A : F) = x) (a : K) :
    (OAI.NumberTheory.ABC.Curve.Hurwitz.fiber A a).ncard = (fiber x (some a)).ncard := by
  have reg (p : fiber x (some a)) : p.1.Reg x :=
    (p.1.value_eq_some_iff.mp p.property).1
  let g (p : fiber x (some a)) : OAI.NumberTheory.ABC.Curve.Hurwitz.fiber A a :=
    ⟨p.1.resHom.comp (Subalgebra.inclusion (ha.le_O (reg p))), by
      change p.1.res (OAI.NumberTheory.ABC.Curve.Hurwitz.parameter K A) = a
      rw [ht]
      exact (p.1.value_eq_some_iff.mp p.property).2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q e
      exact Subtype.ext (ha.inj (reg p) (reg q) (fun y =>
        congrArg (fun f : OAI.NumberTheory.ABC.Curve.Hurwitz.fiber A a => f.val y) e))
    rintro ⟨f, hf⟩
    obtain ⟨P, hp, he⟩ := ha.of_hom f
    have hm : P.value x = some a := by
      refine P.value_eq_some_iff.mpr ⟨hp, ?_⟩
      rw [← ht, he]
      exact hf
    exact ⟨⟨P, hm⟩, Subtype.ext (AlgHom.ext he)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

end Chart

private theorem affine_hurwitz (hx : Nonconstant x) :
    (∀ᶠ a : K in cofinite, (fiber x (some a)).ncard = fdeg x) ∧
    ((fiber x none).ncard = fdeg x →
      ∃ s : Finset K, 2 * (fdeg x : ℤ) + 2 * (genus F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg x : ℤ) - ((fiber x (some a)).ncard : ℤ))) := by
  obtain ⟨_, _, _, _, A, _, _, _, _, ha, _, _, _, ht⟩ := chart_full hx
  obtain ⟨sizes, bound⟩ := OAI.NumberTheory.ABC.Curve.Hurwitz.affine_hurwitz_bound (slim ha.not_field) (good hx ha ht)
  constructor
  · simpa only [fibers ha ht] using sizes.generic
  intro full
  obtain ⟨s, hs⟩ := bound (reduced hx full)
  simp only [fibers ha ht] at hs
  have h2 : 2 ≤ 2 * fdeg x + 2 * genus F := by have := hx.fdeg_pos; omega
  have hi := Int.ofNat_le.mpr hs
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum] at hi
  exact ⟨s, hi.trans (Finset.sum_le_sum (fun a _ => (Nat.cast_sub (hx.ncard_fiber_le (some a))).le))⟩

/-! Moving infinity -/

private theorem eq_inv_value {P Q : Place F} (hx : x ≠ 0) (h : P.value x = Q.value x) :
    P.value x⁻¹ = Q.value x⁻¹ := by
  classical
  have hr (p : Place F) : p.res x = (p.value x).getD 0 := by
    by_cases hp : 0 ≤ p.ord x
    · rw [p.value_eq_some hp]; rfl
    rw [p.res_eq_zero_of_not_reg hp, p.value_eq_none_iff.mpr (not_le.mp hp)]
    rfl
  have hn (p : Place F) : 0 ≤ p.ord x⁻¹ ↔ p.value x ≠ some 0 := by
    rw [p.ord_inv, neg_nonneg, Ne, p.value_eq_iff_van, map_zero, sub_zero, p.van_iff hx, not_lt]
  simp only [Place.value] -- at inverse
  rw [P.res_inv, Q.res_inv, hr P, hr Q]
  simp only [hn P, hn Q, h]

private theorem eq_move {P Q : Place F} (hx : Nonconstant x)
    (h : P.value x = Q.value x) (a : K) :
    P.value (x - algebraMap K F a)⁻¹ = Q.value (x - algebraMap K F a)⁻¹ := by
  apply eq_inv_value (hx.sub_algebraMap a).ne_zero
  open Polynomial in
    have e : 0 < (X - C a).natDegree := by simp
    have hp := P.value_aeval x e
    have hq := Q.value_aeval x e
    rw [map_sub, aeval_X, aeval_C] at hp hq
    rw [hp, hq, h]

private theorem hurwitz (hx : Nonconstant x) :
    ∃ s : Finset (Option K),
      2 * (fdeg x : ℤ) + 2 * (genus F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg x : ℤ) - ((fiber x a).ncard : ℤ)) := by
  obtain ⟨a, ha⟩ := (affine_hurwitz hx).1.exists
  let y := (x - algebraMap K F a)⁻¹
  have hy : Nonconstant y := (hx.sub_algebraMap a).inv
  have hd : fdeg y = fdeg x := by
    unfold y
    rw [fdeg_inv, fdeg, poles_sub_C]
    rfl
  have full : (fiber y none).ncard = fdeg y := by
    rw [← hy.fiberDiv_support, hd, ← ha, ← hx.fiberDiv_support]
    rfl
  obtain ⟨s, hs⟩ := (affine_hurwitz hy).2 full
  rw [hd] at hs
  -- Each y-fiber contains an x-fiber; choose one.
  choose p hp using fun b : K => hy.exists_value (some b)
  let f : K ↪ Option K := ⟨fun b => (p b).value x, fun b c e => by
    have : (p b).value y = (p c).value y := eq_move hx e a
    rw [hp, hp] at this
    exact Option.some.inj this⟩
  refine ⟨s.map f, hs.trans ?_⟩
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [sub_le_sub_iff_left, Int.ofNat_le]
  have sub : fiber x (f b) ⊆ fiber y (some b) :=
    fun P h => (show P.value y = (p b).value y from eq_move hx h a).trans (hp b)
  exact Set.ncard_le_ncard sub (hy.finite_fiber _)

public theorem finish : FunctionFieldTheory where
  toRiemannRochBounds := inferInstance
  generic_fiber hx := (affine_hurwitz hx).1
  hurwitz hx := hurwitz hx

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four
