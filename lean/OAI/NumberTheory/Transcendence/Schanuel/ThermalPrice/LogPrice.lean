module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Surplus

/-!
## Log price bookkeeping
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma LocalPrice.log_le {P : LocalPrice v c t} [Finite X] {x : X → K}
    (hx : x ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ Real.exp a) : P.log LX x ≤ a := by
  rwa [← Real.exp_le_exp, P.exp_log _ hx]

lemma LocalPrice.log_add_le {P : LocalPrice v c t} [Finite X] [Finite Y] {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ Real.exp a * P.ρ LY y) :
    P.log LX x ≤ a + P.log LY y := by
  apply LocalPrice.log_le hx
  rwa [Real.exp_add, P.exp_log _ hy]

lemma two_exp (a : ℝ) : Real.exp (a * Real.log 2) = 2 ^ a := by
  rw [mul_comm,Real.exp_mul,Real.exp_log (by norm_num)]

lemma LocalPrice.log_charge {P : LocalPrice v c t} [Finite X] [Finite Y] {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ 2 ^ a * P.ρ LY y) :
    P.log LX x ≤ a * Real.log 2 + P.log LY y :=
  LocalPrice.log_add_le hx hy (by rwa [two_exp])

lemma sturdy_ground : NonzeroIntegral (1 : Unit → K) := ⟨one_ne_zero, fun _ => isIntegral_one⟩

lemma sturdy_mul {x : X → K} {y : Y → K} (hx : NonzeroIntegral x) (hy : NonzeroIntegral y) :
    NonzeroIntegral (tmul x y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy.ne
  exact ⟨fun h => mul_ne_zero hi hj (congrFun h (i,j)), fun p => (hx.int _).mul (hy.int _)⟩

section
variable [Fintype I] {A : I → Type}

lemma tpi_nz {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) : tpi x ≠ 0 := by
  choose f h using fun i => Function.ne_iff.mp (hx i)
  exact fun h' => Finset.prod_ne_zero_iff.mpr (fun i _ => h i) (congrFun h' f)

lemma sturdy_prod {x : ∀ i, A i → K} (hx : ∀ i, NonzeroIntegral (x i)) : NonzeroIntegral (tpi x) :=
  ⟨tpi_nz fun i => (hx i).ne, fun j =>
    (integralClosure ℤ K).prod_mem fun i _ => (hx i).int (j i)⟩

variable [∀ i, Finite (A i)] (v : Profile) (L : ∀ i, Layout Plane (A i))

lemma cold_prod [∀ i, Nonempty (A i)] (x : ∀ i, A i → K) :
    cold v (Layout.pi L) (tpi x) = ∏ i, cold v (L i) (x i) := by
  unfold cold
  rw [show K.subtype ∘ tpi x = tpi (fun i => K.subtype ∘ x i) by ext; simp, v.prod]

lemma frost_prod [∀ i, Nonempty (A i)] {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    frost v (Layout.pi L) (tpi x) = ∑ i, frost v (L i) (x i) := by
  unfold frost
  rw [cold_prod, Real.log_prod (fun i _ => (cold_pos _ _ (hx i)).ne')]

lemma arch_prod [NumberField K] {v : Profile} (p : LocalFamily K v t) {x : ∀ i, A i → K}
    (hx : ∀ i, x i ≠ 0) :
    arch p (Layout.pi L) (tpi x) = ∑ i, arch p (L i) (x i) := by
  unfold arch
  simp only [LocalPrice.log_prod _ _ hx]
  rw [Finset.expect_sum_comm]

end

lemma exp_frost [Finite X] [Nonempty X] (v : Profile) (L : Layout Plane X)
    {x : X → K} (hx : x ≠ 0) :
    Real.exp (frost v L x) = cold v L x := Real.exp_log (cold_pos v L hx)

lemma frost_shift [Finite X] [Nonempty X] (hv : Stable v) (z : Plane)
    (L : Layout Plane X) (x : X → K) :
    frost v (L.map (z + ·)) x = frost v L x := by unfold frost cold; rw [hv]

lemma dy_sturdy [Finite X] [Nonempty X] [NumberField K] (P : LocalPrice v none t)
    (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    P.log L x ≤ frost v L x := by
  let := Fintype.ofFinite X
  apply LocalPrice.log_le hx.ne
  rw [exp_frost _ _ hx.ne]
  exact (P.upper L x).trans (mul_le_of_le_one_right (cold_nn ..)
    (Real.rpow_le_one (obs_nn ..) (obs_none_le.mpr fun i => dy_integral (hx.int _)) P.tpos.le))

def LocalFamily.shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) : LocalFamily K v t :=
  fun c => ⟨(priceAt p c).shift hv z, LocalPrice.TriangleBound.shift (priceAt_triangle p c) hv z⟩

variable [NumberField K] [Finite X] [Finite Y]

lemma arch_shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) (L : Layout Plane X) (x) :
    arch (LocalFamily.shift hv z p) L x = arch p (L.map (z + ·)) x := rfl

lemma continuous_arch (L : Layout Plane X) (x : X → K) :
    Continuous (fun p : LocalFamily K v t => arch p L x) := by
  simp only [arch,Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun σ _ =>
    (LocalPrice.continuous_log L x).comp (continuous_subtype_val.comp (continuous_apply (some σ))))
    |>.div_const _

lemma continuous_surplus (L : Layout Plane X) (x : X → K) :
    Continuous (surplus L x : LocalFamily K v t → ℝ) :=
  ((continuous_arch L x).add
    ((LocalPrice.continuous_log L x).comp (continuous_subtype_val.comp
      (continuous_apply none)))).sub continuous_const

lemma surplus_ground (p : LocalFamily K v t) : surplus ground 1 p = 0 := by
  simp [surplus,arch,frost,LocalPrice.log]

variable [Nonempty X] [Nonempty Y]

lemma surplus_mul (L : Layout Plane X) (N : Layout Plane Y) {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (p : LocalFamily K v t) :
    surplus (L.prod N) (tmul x y) p = surplus L x p + surplus N y p := by
  simp only [surplus,arch,frost,cold_tmul,LocalPrice.log_mul _ _ _ hx hy,Finset.expect_add_distrib]
  rw [Real.log_mul (cold_pos _ _ hx).ne' (cold_pos _ _ hy).ne']
  ring

lemma surplus_shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) (L : Layout Plane X) (x) :
    surplus L x (LocalFamily.shift hv z p) = surplus (L.map (z + ·)) x p := by
  unfold surplus
  rw [frost_shift hv]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
