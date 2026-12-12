module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SectorCut
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws
import all OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.SectorFormula

-- To reuse panel refinement and mask-purity proofs.

/-!
# Sector formula on a wheel

After lifting local prices we have all values of the absolute value.
Whichever wheel, use the same mask argument: on any sector the
multiplier contributes just a scalar to the price because its
valuation is constant on the sector.

Adapts OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

variable {S X : Type}

structure Laced (f : ValuationType) (t : ℝ) (L : Layout S X) (s : X → ℝ) (d : X → ℂ) : Prop where
  pure : L.Pure d
  values (x) : f.v (d x) = Real.exp (s x/t)

lemma lace (f : ValuationType) (t : ℝ) {L : Layout S X} {s} (hs : IsScore L s) :
    ∃ d, Laced f t L s d := by
  have sur (x : Multiplicative ℝ) : ∃ z, f.v z = Real.exp (x.toAdd / t) := by
    cases f
    · exact ⟨(Real.exp _ : ℝ), Complex.norm_of_nonneg (Real.exp_pos _).le⟩
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.surj _
  choose a ha using sur
  obtain ⟨I,c,g,hg,he⟩ := hs
  refine ⟨fun x => a c * ∏ i ∈ I, a (g i x),
    ⟨I, a c, _, fun i => (hg i).then_apply a,fun x => rfl⟩, fun x => ?_⟩
  rw [map_mul, map_prod,ha]
  simp_rw [ha, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_div, ← add_div]
  congr 2
  simpa using congrArg Multiplicative.toAdd (he x).symm

section
variable {f : ValuationType} {t : ℝ} {L : Layout S X} {s} {d}

lemma Laced.ne (h : Laced f t L s d) (x) : d x ≠ 0 :=
  fun e => Real.exp_ne_zero _ (by rw [← h.values x,e,map_zero])

lemma Laced.mul_ne (h : Laced f t L s d) {x : X → ℂ} (hx : x ≠ 0) : x * d ≠ 0 :=
  fun e => hx (funext fun i => (mul_eq_zero.mp (congrFun e i)).resolve_right (h.ne _))

lemma Laced.pow (h : Laced f t L s d) (n : ℕ) :
    Laced f t (L.pow n) (total s n) (tpow d n) := by
  refine ⟨Layout.pure_tpi (fun _ => h.pure), fun x => ?_⟩
  simp [tpow,tpi,total,Finset.sum_div,Real.exp_sum,h.values]
end

variable (o : Wheel) [Fintype X] [Nonempty X]
variable {A : Layout Plane X} {x : X → ℂ} {s : X → ℝ} {d : X → ℂ}

lemma cost_pos (A : Layout Plane X) (hx : x ≠ 0) : 0 < o.cost A x := by
  induction o using Wheel.split
  · exact Thermal.pos _ _ hx
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.pos _ _ hx

lemma cost_zero (A : Layout Plane X) : o.cost A 0 = 0 := by
  induction o using Wheel.split
  · exact Thermal.zero ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.zero ..

private lemma pay {b} {m} (p : A.Pure m) (hb : ∀ i, o.v (m i) ≤ Real.exp (b/o.t))
    (x : X → ℂ) :
    o.cost A (m * x) ≤ Real.exp b * o.cost A x := by
  rw [← show Real.exp (b/o.t) ^ o.t = Real.exp b by
    rw [← Real.exp_mul, div_mul_cancel₀ _ o.t_pos.ne']]
  induction o using Wheel.split
  · exact Thermal.mask_bound _ p hb x
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.mask_bound _ p hb x

private lemma dyed (h : Laced o.fire o.t A s d) (x : X → ℂ)
    {m : X → ℂ} (p : A.Pure m) (hm : ∀ i, m i = 0 ∨ m i = 1)
    {b} (hb : ∀ i, m i ≠ 0 → s i = b) :
    o.cost A (m * (x * d)) = o.cost A (m * x) * Real.exp b := by
  rw [mul_comm _ (Real.exp b)]
  apply le_antisymm
  · rw [show m * (x * d) = (m * d) * (m * x) by
      ext i; rcases hm i with e|e <;> simp [e,mul_comm]]
    refine pay o (p.mul h.pure) (fun i => ?_) _
    rcases hm i with e|e
    · simp [e]; positivity
    rw [e,one_mul,h.values,hb i (by simp [e])]
  · rw [← le_inv_mul_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    conv_lhs =>
      rw [show m*x = (m * d⁻¹) * (m * (x*d)) by
        ext i; rcases hm i with e|e <;> simp [e]; field_simp [h.ne]]
    have hp : A.Pure d⁻¹ :=
      h.pure.hom (⟨⟨Inv.inv, inv_one⟩, mul_inv⟩ : ℂ →* ℂ)
    refine pay o (p.mul hp) (fun i => ?_) _
    rcases hm i with e|e
    · simp [e]; positivity
    rw [e,one_mul,Pi.inv_apply,map_inv₀,h.values,hb i (by simp [e]), neg_div,Real.exp_neg]

private lemma cost_pow (A : Layout Plane X) (x : X → ℂ) (n : ℕ) :
    o.cost (A.pow n) (tpow x n) = o.cost A x ^ n := by
  induction o using Wheel.split
  · exact Thermal.pow ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.pow ..

private lemma masked (x : X → ℂ) {m : X → ℂ} (p : A.Pure m)
    (hm : ∀ i, m i = 0 ∨ m i = 1) :
    o.cost A (m * x) ≤ o.cost A x := by
  simpa using pay o p (b := 0) (fun i => by rcases hm i with e|e <;> simp [e]) x

open OAI.NumberTheory.Transcendence.PeriodRelations in
private lemma cap {b} (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector A n, o.cost (A.pow n) (piece q x) ≤ b ^ n) :
    o.cost A x ≤ b := by
  induction o using Wheel.split
  case arch r =>
    rw [show x = weigh r.t x 0 by ext; simp [weigh_apply]]
    apply (thermal_le_iff r.price (IsScore.zero _) hb).mpr
    intro n hn q
    simp only [total,Pi.zero_apply,Finset.sum_const_zero,Real.exp_zero,mul_one]
    exact h n hn q
  case frost box r =>
    let B := insert 0 A.finite_supp.toFinset
    have hw := TensorCost.width_nonneg B
    refine Profile.le_of_slow (Keys A) hb hw (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero, one_mul]
      exact Real.one_le_rpow (by norm_num) (mul_nonneg hw (bits_nonneg _))
    rw [← cost_pow, ← sum_piece A, mul_comm (width B), Real.rpow_mul (by positivity),
        rpow_bits, mul_comm]
    have hsupp : (A.pow n).supp ⊆ B := (A.supp_pow _).trans (by simp [B])
    exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.sum_le r.price (Finset.insert_nonempty ..) hsupp (h n hn)

private lemma sector_calc (h : Laced o.fire o.t A s d)
    {n} {m : (Fin n → X) → ℂ} (p : (A.pow n).Pure m)
    (hm : ∀ i, m i = 0 ∨ m i = 1)
    {a} (ha : ∀ i, m i ≠ 0 → total s n i = a) (b) :
    o.cost (A.pow n) (m * tpow (x*d) n) ≤ Real.exp b ^ n ↔
      (m * tpow x n ≠ 0 →
        Real.log (o.cost (A.pow n) (m * tpow x n)) + a ≤ n * b) := by
  have e : tpow (x*d) n = tpow x n * tpow d n := by
    ext; simp [tpow,tpi,Finset.prod_mul_distrib]
  rw [e, dyed o (h.pow n) _ p hm ha]
  by_cases hn : m * tpow x n = 0
  · rw [hn, cost_zero, zero_mul]; exact iff_of_true (by positivity) (by simp)
  rw [imp_iff_right hn, ← Real.exp_le_exp (x := _ + a), Real.exp_add,
    Real.exp_log (cost_pos o _ hn), Real.exp_nat_mul]

private lemma slice (x : X → ℂ) (hx : x ≠ 0) {b} (hb : o.cost A x ≤ Real.exp b)
    {n} {m : (Fin n → X) → ℂ} (p : (A.pow n).Pure m)
    (hm : ∀ i, m i = 0 ∨ m i = 1) :
    o.cost (A.pow n) (m * tpow x n) ≤ Real.exp b ^ n := by
  refine (masked o _ p hm).trans ?_
  rw [cost_pow]
  exact pow_le_pow_left₀ (cost_pos o _ hx).le hb n

omit [Nonempty X] in
private lemma bit {n} (q : Sector A n) (i) :
    mask ℂ q i = 0 ∨ mask ℂ q i = 1 := by unfold mask; split <;> simp

lemma lacquer (hs : IsScore A s) (h : Laced o.fire o.t A s d) (hx : x ≠ 0) (b) :
    Real.log (o.cost A (x * d)) ≤ b ↔
      ∀ n, 0 < n → ∀ q : Sector A n, piece q x ≠ 0 →
        Real.log (o.cost (A.pow n) (piece q x)) + total s n (sample q) ≤ n * b := by
  rw [Real.log_le_iff_le_exp (cost_pos o _ (h.mul_ne hx))]
  have e (n) (q : Sector A n) :
      o.cost (A.pow n) (mask ℂ q * tpow (x*d) n) ≤ Real.exp b ^ n ↔
        (piece q x ≠ 0 →
         Real.log (o.cost (A.pow n) (piece q x)) + total s n (sample q) ≤ n * b) := by
    rw [piece, mul_comm (tpow x n)]
    exact sector_calc o h (mask_pure _ _) (bit q) (fun _ => total_mask hs) _
  exact ⟨fun g _ _ q => (e _ q).mp (slice o _ (h.mul_ne hx) g (mask_pure _ _) (bit q)),
    fun g => cap o (Real.exp_pos b).le (fun n hn q => by
      rw [piece,mul_comm]
      exact (e n q).mpr (g n hn q))⟩

lemma overlay [Fintype S] {L : Layout S X} (u : CoordinateExponents L) (fine : Set S) (pos : S → Plane)
    (h : Laced o.fire o.t (L.map pos) (stain u) d) (hx : x ≠ 0) (b) :
    Real.log (o.cost (L.map pos) (x*d)) ≤ b ↔
      ∀ n, 0 < n → ∀ w : Fin n → X, panel u fine x w ≠ 0 →
        Real.log (o.cost ((L.map pos).pow n) (panel u fine x w)) +
          total (stain u) n w ≤ n * b := by
  constructor
  · rw [Real.log_le_iff_le_exp (cost_pos o _ (h.mul_ne hx))]
    intro g n _ w
    have p := foil_pure u fine pos w
    have k (i) : foil u fine w i = 0 ∨ foil u fine w i = 1 := by
      unfold foil; split <;> simp
    exact (sector_calc o h p k (fun _ e => (foil_total u fine e).symm) b).mp
      (slice o _ (h.mul_ne hx) g p k)
  · rw [lacquer o ((facets.additive _ u).map pos) h hx]
    intro g n hn q hq
    refine le_trans ?_ (g n hn _ (refine_ne u fine pos x q hq))
    apply add_le_add_left
    apply Real.log_le_log (cost_pos o _ hq)
    rw [refine_piece u fine]
    exact masked o _ (mask_pure _ _) (bit q)

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
