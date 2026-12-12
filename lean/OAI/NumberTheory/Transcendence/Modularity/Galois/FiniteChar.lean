module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.UnitParam
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# Finite inertia on characters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local

open Multiplicative Topology Filter

variable {p q : Nat.Primes}

private lemma torsion_of_tendsto {x : Qpbar p} (hp : q ≠ p)
    (h : Tendsto (fun n : ℕ ↦ x ^ q.val ^ n) atTop (𝓝 1)) :
    ∃ n : ℕ, x ^ q.val ^ n = 1 := by
  let y (n : ℕ) := x ^ q.val ^ n
  let s (z : Qpbar p) := ∑ i ∈ Finset.range q.val, z ^ i
  have hone : ‖s 1‖ = 1 := by
    simp [s]
    rw [← map_natCast (algebraMap ℚ_[p] (Qpbar p)), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes p.2 q.2).mpr (fun e ↦ hp (Subtype.ext e.symm))
  have ev : ∀ᶠ n in atTop, ‖y (n+1) - 1‖ = ‖y n - 1‖ := by
    have h' : Tendsto (fun n ↦ s (y n)) atTop (𝓝 (s 1)) :=
      (Continuous.tendsto (show Continuous s by unfold s; fun_prop) 1).comp h
    filter_upwards [h' (Metric.ball_mem_nhds _ (show 0 < ‖s 1‖ by rw [hone]; exact zero_lt_one))]
      with n hn
    change dist (s (y n)) (s 1) < _ at hn
    rw [dist_eq_norm] at hn
    have he : y (n+1)-1 = s (y n) * (y n - 1) := by
      rw [show y (n+1) = y n ^ q.val by unfold y; rw [ pow_succ, pow_mul]]
      exact (geom_sum_mul ..).symm
    rw [he, norm_mul, PadicComplex.LogTheory.norm_eq_of_sub_lt hn, hone, one_mul]
  obtain ⟨n, hn⟩ := eventually_atTop.mp ev
  have norm_t : Tendsto (fun i => ‖y i - 1‖) atTop (𝓝 0) := by
    simpa using (h.sub_const 1).norm
  have h0 : ‖y n - 1‖ = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) norm_t
    filter_upwards [eventually_ge_atTop n] with i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact ih.trans (hn _ hi).symm
  exact ⟨n, sub_eq_zero.mp (norm_eq_zero.mp h0)⟩

lemma finite_range_addPadic (hp : q ≠ p)
    {χ : Multiplicative ℤ_[q] →* (Qpbar p)ˣ} (hc : Continuous χ) :
    (Set.range χ).Finite := by
  have ht : Tendsto (fun n : ℕ ↦ (ofAdd (1 : ℤ_[q])) ^ q.val ^ n) atTop (𝓝 1) := by
    simp_rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, Nat.cast_pow]
    change Tendsto (fun n ↦ (q.val : ℤ_[q]) ^ n) _ (𝓝 0)
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    change ‖((q.val : ℤ_[q]) : ℚ_[q])‖ < 1
    rw [PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  have ht' := ((Units.continuous_val.comp hc).tendsto 1).comp ht
  simp only [Function.comp_def, map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] at ht'
  obtain ⟨n, hn⟩ := torsion_of_tendsto hp ht'
  have ho : IsOfFinOrder (χ (ofAdd 1)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, pow_pos q.2.pos n, Units.ext (by
      rw [Units.val_pow_eq_pow_val, hn, Units.val_one])⟩
  apply ho.finite_powers.subset
  rintro _ ⟨y, rfl⟩
  change χ (ofAdd y.toAdd) ∈ _
  refine PadicInt.denseRange_natCast.induction_on y.toAdd
    (ho.finite_powers.isClosed.preimage hc) ?_
  intro i
  exact ⟨i, by simp [← map_pow, ← ofAdd_nsmul]; rfl⟩

lemma finite_range_units (hp : q ≠ p)
    {χ : ℤ_[q]ˣ →* (Qpbar p)ˣ} (hc : Continuous χ) :
    (Set.range χ).Finite := by
  let f := χ.comp (UnitParam.equiv q).symm.toMulEquiv.toMonoidHom
  have hf : Continuous f := hc.comp (UnitParam.equiv q).symm.continuous
  have hi := finite_range_addPadic hp (χ := f.comp (MonoidHom.inr _ _))
    (hf.comp (continuous_const.prodMk continuous_id))
  apply (((Set.finite_range (fun t => f (t, 1))).prod hi).image (fun z => z.1 * z.2)).subset
  rintro _ ⟨y,rfl⟩
  obtain ⟨⟨t,x⟩, rfl⟩ := (UnitParam.equiv q).symm.surjective y
  refine ⟨(f (t,1), f (1,x)), ⟨⟨t,rfl⟩,⟨x,rfl⟩⟩, ?_⟩
  change _ * _ = f (t,x)
  simp [← map_mul]

lemma finite_image_inertia [LocalKW] (hp : q ≠ p)
    {χ : GQp q →* (Qpbar p)ˣ} (hc : Continuous χ) :
    (χ '' (inertia q)).Finite := by
  obtain ⟨θ, hθ, he⟩ := exists_cyc_inertia_char hc
  apply (finite_range_units hp hθ).subset
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_, (he y hy).symm⟩

lemma exists_unram_OBar (q : Nat.Primes) (x : (OBar p)ˣ) :
    ∃ χ : GQp q →* (OBar p)ˣ,
      Continuous χ ∧ χ (Frob q) = x ∧ ∀ i ∈ inertia q, χ i = 1 := by
  obtain ⟨F, hF, y, he⟩ := ((largeCoeff_fd p).and (largeCoeff_mem_int x.val)).exists
  let f := algebraMap (integers F) (OBar p)
  have hy : IsUnit y := IsLocalHom.map_nonunit (f := f) y (by exact he.symm ▸ x.isUnit)
  have : TotallyDisconnectedSpace (integers F)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  refine ⟨(Units.map f.toMonoidHom).comp (unramChar q hy.unit),
    (Units.continuous_map (f := f.toMonoidHom) (continuous_algebraMap ..)).comp
      (continuous_unramChar _), ?_, ?_⟩
  · rw [MonoidHom.comp_apply, unramChar_Frob]
    exact Units.ext he
  · intro i hi
    rw [MonoidHom.comp_apply, unramChar_inertia _ hi, map_one]

end OAI.NumberTheory.Transcendence.Modularity
