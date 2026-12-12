module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Generic

/-!
# Extension of price bounds to complex tensors

After applying an embedding, approximate tensor powers by algebraic tuples in the span of the
Galois orbit. Continuity and an asymptotic bound on the span extend the inequality to ℂ.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {w v : Profile} {σ : Arch} {P : Thermal 1}

open scoped Matrix Matrix.Norms.L2Operator Classical

section

variable [Fintype X] [Fintype Y]

lemma eval_bound [Nonempty X] (h : Generic w v) (hp : AdmissiblePrice P w σ)
    (L : Layout Plane X) (x : X → ℂ) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) := by
  refine ge_of_tendsto ((tendsto_id'.mpr
    (nhdsWithin_le_nhds (s := Set.Ioi (v.ρ L x)))).mul_const _) ?_

  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay L x ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  change _ ≤ a * _
  apply le_of_pow_le_pow_left₀ pos.ne' (mul_nonneg hn (eu_nonneg _))
  rw [← P.pow, mul_pow, ← eu_tpow, ← map_pow_tensor]
  have hc : IsClosed {y | P.ρ (L.pow n) y ≤ a ^ n * eu y} :=
    isClosed_le (P.continuous _) (by fun_prop)
  refine closure_minimal ?_ hc (dense_hull σ (tpow x n))
  rintro _ ⟨y,⟨hy,hya⟩, rfl⟩
  refine (hp.upper _ hya).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (bound y hy) (eu_nonneg _)

abbrev Rect (n : ℕ) (X Y : Type) := Fin n → X × Y

def flat {n} (x : Rect n X Y → ℂ) : Matrix (Fin n → X) (Fin n → Y) ℂ :=
  Matrix.of fun i j => x (fun l => (i l, j l))

omit [Fintype X] in
lemma flat_pow (M : Matrix X Y ℂ) (y : Y → ℂ) (n : ℕ) :
    flat (tpow (vec M) n) *ᵥ tpow y n = tpow (M *ᵥ y) n := by
  ext i
  simp [Matrix.mulVec, dotProduct, flat, vec, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma flat_op {M : Matrix X Y ℂ} {b : ℝ} (hop : Op M b) (n : ℕ) :
    ‖flat (tpow (vec M) n)‖ ≤ b ^ n :=
  (op_iff ..).mp (by simpa using! Op.pi (fun _ : Fin n => hop))

omit [Fintype X] [Fintype Y] in
lemma flat_cont (n : ℕ) : Continuous (flat (n := n) (X := X) (Y := Y)) := by
  unfold flat
  fun_prop

variable [Nonempty X] [Nonempty Y] (L : Layout Plane X) (R : Layout Plane Y)

lemma pass_kernel (hp : AdmissiblePrice P w σ) {n : ℕ} {x : Rect n X Y → ℂ} {a : ℝ}
    (ha : ∀ z ∈ hull x, w.ρ ((L.prod R).pow n) z ≤ a) (y) :
    P.ρ (L.pow n) (flat (σ ∘ x) *ᵥ y) ≤ a * ‖flat (σ ∘ x)‖ * P.ρ (R.pow n) y := by
  have hc : IsClosed {z : Rect n X Y → ℂ |
      P.ρ (L.pow n) (flat z *ᵥ y) ≤ a * ‖flat z‖ * P.ρ (R.pow n) y} :=
    isClosed_le ((P.continuous _).comp ((flat_cont n).matrix_mulVec continuous_const))
      ((continuous_const.mul (flat_cont n).norm).mul continuous_const)
  refine closure_minimal ?_ hc (dense_hull σ x)
  rintro _ ⟨z,⟨hz,hza⟩, rfl⟩
  have hw : w.ρ ((L.pow n).prod (R.pow n)) (vec (flat z)) ≤ a := by
    refine le_trans ?_ (ha z hz)
    exact w.pull (f := fun p i => (p.1 i, p.2 i))
      (fun _ _ _ e i => ⟨e.1 i,e.2 i⟩) (fun _ => rfl)
  refine (hp.kernel (L.pow n) (R.pow n) (M := flat z) (fun _ _ => hza _)
    (Op.norm _) y).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (P.nonneg ..)

lemma kernel_bound (h : Generic w v) (hp : AdmissiblePrice P w σ)
    {M : Matrix X Y ℂ} {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ L (M.map σ *ᵥ y) ≤ v.ρ (L.prod R) (vec M) * b * P.ρ R y := by
  let c := v.ρ (L.prod R) (vec M)
  have ht : Tendsto (fun a => a) (𝓝[>] c) (𝓝 c) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine ge_of_tendsto ((ht.mul_const b).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay _ _ ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  apply le_of_pow_le_pow_left₀ pos.ne'
    (mul_nonneg (mul_nonneg hn hop.1) (P.nonneg ..))
  have e := pass_kernel L R hp bound (tpow y n)
  rw [map_pow_tensor, show σ ∘ vec M = vec (M.map σ) from rfl,
    flat_pow, P.pow, P.pow] at e
  rw [mul_pow,mul_pow]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (flat_op hop n) (pow_nonneg hn n))
    (pow_nonneg (P.nonneg ..) n))

end

public structure Global (v : Profile) : Prop extends Seed v where
  extend {P : Thermal 1} {σ : Arch} : AdmissiblePrice P v σ → ProfileBound P v σ ⊤
  invariant {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x)
    {σ : Arch} : Fix σ → v.ρ L (σ ∘ x) = v.ρ L x

public theorem globals (src : TensorHeight.HeightObstruction) (pay : BridgeBound) : ∃ v, Global v := by
  obtain ⟨w,hw⟩ := seed src pay
  obtain ⟨v,h⟩ := generic hw.toTightConic
  have e {P} {σ} : AdmissiblePrice P v σ ↔ AdmissiblePrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [← h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
  refine ⟨v, ⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_,?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,hP,p⟩ := hw.weak m hx ints
    exact ⟨σ,P,e.mpr hP, by simpa [due,ice,h.agree _ alg] using p⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_bound h (e.mp hp) L x
  · intro X Y _ _ _ _ L R M _ b hop y
    rw [Real.rpow_one]
    exact kernel_bound L R h (e.mp hp) hop y

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
