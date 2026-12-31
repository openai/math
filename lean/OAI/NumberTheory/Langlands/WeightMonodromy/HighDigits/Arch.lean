module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Jets
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.Complex.Circle

/-!
# Archimedean coefficient estimates for polynomial remainders

For roots in the disk of radius R, the coefficient vector of the
remainder of X^j is bounded above, and below provided s > 0,
by constants times R^j j^s, where s is maximum excess multiplicity
on the rim. For the single-coefficient lower bound use a leading jet
witness, and recurrence of unit phases.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open Polynomial Filter Topology Asymptotics

/-- Joint (pointwise) return of all unit phases. -/
def returns : Filter ℕ :=
  atTop ⊓ comap (fun n => (id : Circle → Circle) ^ n) (𝓝 1)

lemma phase {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n => z ^ n) returns (𝓝 1) := by
  let u : Circle := ⟨z, by change dist z 0 = 1; simpa using hz⟩
  have t : Tendsto (fun n => (id : Circle → Circle) ^ n) returns (𝓝 1) :=
    tendsto_comap.mono_left inf_le_right
  let hu : Tendsto (fun n => ((u ^ n : Circle) : ℂ)) returns (𝓝 1) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp t u)
  simpa only [Circle.coe_pow] using hu

/-- Predicate holds at least once in every sufficiently long interval. -/
def Often (P : ℕ → Prop) : Prop :=
  ∃ L, ∀ n, ∃ k, n ≤ k ∧ k ≤ n + L ∧ P k

private lemma often_aux {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (g : G) {V : Set G} (hV : IsOpen V) (one : 1 ∈ V) :
    Often fun k => g ^ k ∈ V := by
  let S := Set.range (fun k : ℕ => g ^ k)
  let U (k : ℕ) := {x | x / g ^ k ∈ V}
  have cov : closure S ⊆ ⋃ k, U k := by
    intro x hx
    let T := {y | x / y ∈ V}
    have op : IsOpen T := hV.preimage (by fun_prop)
    obtain ⟨_, h, k, rfl⟩ := mem_closure_iff.mp hx T op (by simpa [T] using one)
    exact Set.mem_iUnion.mpr ⟨k, h⟩
  obtain ⟨F, hF⟩ := isClosed_closure.isCompact.elim_finite_subcover U
    (fun _ => hV.preimage (by fun_prop)) cov
  let L := F.sup id
  refine ⟨L, fun n => ?_⟩
  have h := hF (subset_closure (show g ^ (n + L) ∈ S from ⟨_, rfl⟩))
  obtain ⟨k, hk, hh⟩ := Set.mem_iUnion₂.mp h
  have le : k ≤ L := Finset.le_sup (f := id) hk
  refine ⟨n + L - k, by omega, by omega, ?_⟩
  dsimp only
  rw [pow_sub _ (by omega), ← div_eq_mul_inv]
  exact hh

lemma often_returns {P : ℕ → Prop} (h : ∀ᶠ k in returns, P k) : Often P := by
  obtain ⟨_, ha, _, hb, sub⟩ := mem_inf_iff.mp h
  obtain ⟨n, hn⟩ := mem_atTop_sets.mp ha
  obtain ⟨V, hV, vh⟩ := mem_comap.mp hb
  obtain ⟨U, uv, op, one⟩ := mem_nhds_iff.mp hV
  obtain ⟨L, hl⟩ := often_aux (id : Circle → Circle) op one
  refine ⟨n + L, fun m => ?_⟩
  obtain ⟨k, hk, hi, ho⟩ := hl (m + n)
  exact ⟨k, by omega, by omega, sub.ge ⟨hn k (by omega), vh (uv ho)⟩⟩

section Scalar

private lemma choose_top (t : ℕ) :
    Tendsto (fun j : ℕ => (j.choose t : ℝ) / (j : ℝ) ^ t)
      atTop (𝓝 (1 / t.factorial : ℝ)) := by
  refine ((isEquivalent_choose t).div
    (IsEquivalent.refl (u := fun j : ℕ => (j : ℝ) ^ t))).symm.tendsto_nhds ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  change (1 : ℝ) / t.factorial = (j : ℝ) ^ t / t.factorial / (j : ℝ) ^ t
  field_simp

private lemma choose_small {t s : ℕ} (h : t < s) :
    Tendsto (fun j : ℕ => (j.choose t : ℝ) / (j : ℝ) ^ s) atTop (𝓝 0) := by
  have top : Tendsto (fun j : ℕ => (j : ℝ) ^ (s-t)) atTop atTop :=
    (tendsto_pow_atTop (by omega : s-t ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ((choose_top t).div_atTop top).congr ?_
  intro j
  rw [div_div, ← pow_add, Nat.add_sub_of_le h.le]

variable {R r : ℝ}

private lemma scalar_norm (hR : 0 < R) (hr : 0 ≤ r) (le : r ≤ R)
    (s t : ℕ) (h : r = R → t ≤ s) :
    Tendsto (fun j : ℕ =>
      (j.choose t : ℝ) * r ^ (j-t) / ((j : ℝ) ^ s * R ^ j)) atTop
      (𝓝 (if r = R ∧ t = s then (1 : ℝ) / s.factorial / R ^ s else 0)) := by
  rcases hr.eq_or_lt with eq | pos
  · subst r
    rw [ite_eq_right (fun e => hR.ne e.1)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop t] with j hj
    simp [show j-t ≠ 0 by omega]
  rcases le.eq_or_lt with eq | lt
  · subst r
    suffices ht : Tendsto (fun j : ℕ => (j.choose t : ℝ) / (j : ℝ) ^ s / R ^ t)
        atTop (𝓝 (if R = R ∧ t = s then (1 : ℝ) / s.factorial / R ^ s else 0)) by
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop t] with j hj
      have : 0 < j := by omega
      rw [pow_sub₀ _ pos.ne' hj.le]
      field_simp
    rcases (h rfl).eq_or_lt with eq | lt
    · subst t
      simpa using (choose_top s).div_const (R ^ s)
    · simpa [lt.ne] using (choose_small lt).div_const (R ^ t)
  rw [ite_eq_right (fun e => lt.ne e.1)]
  have geo := tendsto_pow_const_mul_const_pow_of_lt_one t
    (show 0 ≤ r / R by positivity) ((div_lt_one hR).mpr lt)
  have inv : Tendsto (fun j : ℕ => ((j : ℝ)⁻¹)^s) atTop (𝓝 (0^s)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow s
  have a := (((choose_top t).mul geo).mul inv).div_const (r ^ t)
  rw [mul_zero, zero_mul, zero_div] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop t] with j hj
  have : 0 < j := by omega
  rw [pow_sub₀ _ pos.ne' hj.le, div_pow, inv_pow]
  field_simp

private lemma scalar_return {z : ℂ} (hR : 0 < R) (hz : ‖z‖ = R) (s m : ℕ) :
    Tendsto (fun k : ℕ =>
      let j := k + (s+m)
      (j.choose s : ℂ) * z ^ (j-s) / ((j : ℂ) ^ s * (R : ℂ) ^ j)) returns
      (𝓝 ((1 : ℂ) / s.factorial / (R : ℂ) ^ (s+m) * z ^ m)) := by
  have one := phase (z := z / R) (by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne'])
  have top : Tendsto (fun k => k + (s+m)) returns atTop :=
    (tendsto_add_atTop_nat _).mono_left inf_le_left
  have a := (((((choose_top s).comp top).ofReal).mul one).div_const
    ((R : ℂ) ^ (s+m))).mul_const (z ^ m)
  rw [mul_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] at a
  refine a.congr fun k => ?_
  dsimp only [Function.comp_apply]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [show k + (s+m) - s = k + m by omega, pow_add z, pow_add (R : ℂ) k, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Scalar

def rim (R : ℝ) (z : ℂ) : Prop := ‖z‖ = R

structure Disk (p : ℂ[X]) (R : ℝ) : Prop where
  monic : p.Monic
  pos : 0 < R
  bound : ∀ z ∈ p.roots, ‖z‖ ≤ R

namespace Disk

open scoped Classical

variable {p : ℂ[X]} {R : ℝ} (d : Disk p R)

local notation "s" => excess p (rim R)
local notation "Ψ" => hermite (IsAlgClosed.splits p)

private def v (p : ℂ[X]) (R : ℝ) (j : ℕ) :=
  (((j : ℂ) ^ excess p (rim R) * (R : ℂ) ^ j)⁻¹) • cols p (X ^ j %ₘ p)

include d

private lemma norm_v (j) :
    ‖v p R j‖ = ‖cols p (X ^ j %ₘ p)‖ / ((j : ℝ) ^ s * R ^ j) := by
  rw [v, norm_smul, norm_inv, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg d.pos.le, Complex.norm_natCast, div_eq_inv_mul]

private lemma jet_v (j : ℕ) (i : Hole p) :
    Ψ (v p R j) i = (j.choose i.2.val : ℂ) * i.1.val ^ (j - i.2.val) /
      ((j : ℂ) ^ s * (R : ℂ) ^ j) := by
  rw [v, map_smul, Pi.smul_apply, hermite_mod _ d.monic, smul_eq_mul, div_eq_inv_mul]

private lemma norm_limit (i : Hole p) :
    Tendsto (fun j => ‖Ψ (v p R j) i‖) atTop
      (𝓝 (if rim R i.1.val ∧ i.2.val = s then (1 : ℝ) / (s).factorial / R ^ s else 0)) := by
  have hz := Multiset.mem_toFinset.mp i.1.property
  simp_rw [d.jet_v, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg d.pos.le]
  refine scalar_norm d.pos (norm_nonneg _) (d.bound _ hz) _ _ (fun e => ?_)
  exact le_trans (Nat.le_sub_one_of_lt i.2.isLt) (le_excess hz (show rim R i.1.val from e))

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ‖cols p (X ^ j %ₘ p)‖ ≤ C * ((j : ℝ) ^ s * R ^ j) := by
  have h := d.pos
  let B := (1 : ℝ) / (s).factorial / R ^ s
  have pos : 0 < B := by unfold B; positivity
  have lim : ∀ᶠ j in atTop, ‖Ψ (v p R j)‖ ≤ B + 1 := by
    simp only [pi_norm_le_iff_of_nonneg (show 0 ≤ B + 1 by positivity)]
    refine eventually_all.mpr fun i => (d.norm_limit i).eventually (ge_mem_nhds ?_)
    split
    · exact lt_add_one _
    · positivity
  let f := (Ψ).toContinuousLinearEquiv.symm.toContinuousLinearMap
  refine ⟨‖f‖ * (B + 1) + 1, by positivity, ?_⟩
  filter_upwards [lim, eventually_gt_atTop 0] with j lim pos
  rw [← div_le_iff₀ (by positivity), ← d.norm_v]
  have a := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left lim (norm_nonneg f))
  change ‖(Ψ).symm (Ψ _)‖ ≤ _ at a
  rw [LinearEquiv.symm_apply_apply] at a
  exact a.trans (le_add_of_nonneg_right zero_le_one)

theorem lower (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    C * ((j : ℝ) ^ s * R ^ j) ≤ ‖cols p (X ^ j %ₘ p)‖ := by
  have h := d.pos
  obtain ⟨z, hz, ho, hi⟩ := hit_excess hs
  let i : Hole p := ⟨⟨z, Multiset.mem_toFinset.mpr hz⟩, ⟨s, hi⟩⟩
  let B := (1 : ℝ) / (s).factorial / R ^ s
  have pos : 0 < B := by unfold B; positivity
  have lim := d.norm_limit i
  rw [ite_eq_left ⟨ho, rfl⟩] at lim
  let f := (Ψ).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(B/2) / (‖f‖ + 1), by positivity, ?_⟩
  filter_upwards [lim.eventually (le_mem_nhds (half_lt_self pos)), eventually_gt_atTop 0]
    with j b hj
  rw [← le_div_iff₀ (by positivity), ← d.norm_v, div_le_iff₀ (by positivity), mul_comm]
  exact b.trans ((norm_le_pi_norm (Ψ (v p R j)) i).trans ((f.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))))

variable {m : ℕ} {H : ℂ[X]}

private lemma return_v (w : Witness p (rim R) m H) :
    Tendsto (fun k => v p R (k + (s+m))) returns
      (𝓝 (((1 : ℂ) / (s).factorial / (R : ℂ) ^ (s+m)) • cols p H)) := by
  apply (Ψ).toContinuousLinearEquiv.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  change Tendsto (fun k => Ψ (v p R (k + (s+m)))) _ (𝓝 (Ψ _))
  rw [map_smul, hermite_cols _ _ w.2.1]
  refine tendsto_pi_nhds.mpr fun i => ?_
  rw [Pi.smul_apply, jet_apply, w.1 _ (Multiset.mem_toFinset.mp i.1.property) _ i.2.isLt]
  split
  · rename_i h
    simp_rw [d.jet_v, h.2]
    exact scalar_return d.pos h.1 s m
  · rename_i h
    rw [smul_zero]
    have lim := d.norm_limit i
    rw [ite_eq_right h, ← tendsto_zero_iff_norm_tendsto_zero] at lim
    exact lim.comp ((tendsto_add_atTop_nat _).mono_left inf_le_left)

theorem lower_top (deg : 0 < p.natDegree) (w : Witness p (rim R) m H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in returns,
      let j := k + (s+m)
      C * ((j : ℝ) ^ s * R ^ j) ≤ ‖(X ^ j %ₘ p).coeff (p.natDegree - 1)‖ := by
  have h := d.pos
  let z := ((1 : ℂ) / (s).factorial / (R : ℂ) ^ (s+m)) * H.coeff (p.natDegree - 1)
  have ne : z ≠ 0 :=
    mul_ne_zero (div_ne_zero (div_ne_zero one_ne_zero
      (by exact_mod_cast Nat.factorial_ne_zero _))
      (pow_ne_zero _ (by exact_mod_cast h.ne'))) w.2.2
  have pos := norm_pos_iff.mpr ne
  let i : Fin p.natDegree := ⟨p.natDegree - 1, by omega⟩
  have lim : Tendsto (fun k => ‖v p R (k + (s+m)) i‖) returns (𝓝 ‖z‖) :=
    (tendsto_pi_nhds.mp (d.return_v w) i).norm
  have top : Tendsto (fun k => k + (s+m)) returns atTop :=
    (tendsto_add_atTop_nat _).mono_left inf_le_left
  refine ⟨‖z‖ / 2, by positivity, ?_⟩
  filter_upwards [lim.eventually (le_mem_nhds (half_lt_self pos)),
    top.eventually (eventually_gt_atTop 0)] with k b hk
  intro j
  have : 0 < j := hk
  rw [← le_div_iff₀ (by positivity)]
  change ‖z‖ / 2 ≤ ‖v p R j i‖ at b
  conv_rhs at b =>
    rw [v, Pi.smul_apply, norm_smul, norm_inv, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg h.le, Complex.norm_natCast, ← div_eq_inv_mul]
  exact b

end Disk
end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
