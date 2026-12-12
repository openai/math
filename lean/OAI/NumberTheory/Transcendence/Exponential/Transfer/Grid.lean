module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Separator

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Arithmetic grids meet sets of positive measure

Use two roots of unity per complex coordinate, with an additive translation.
This gives a net on any fixed bounded set (after a fixed dilation)
for **any** embedding, with radius proportional to the grid cardinality
to the optimal power (-1/real dimension). By volume counting, positive
measure forces a positive fraction of the grid into any neighborhood
as the mesh tends to zero; the fraction bound does not depend on how
small the neighborhood is. Averaging, if given a positive-measure set
for each embedding with uniform mesh threshold, we can hit their
neighborhoods simultaneously for a positive fraction of embeddings.
We can do this for a Zariski-dense set of points by varying translations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open MeasureTheory Metric
namespace Grid

open Complex in
lemma circle (σ : qbar →+* ℂ) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) [NeZero n] :
    ∃ ζ : rootsOfUnity n qbar, dist u (σ ζ.val) ≤ Real.pi / n := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let x := (u^n).arg / n
  let w := exp (x * I)
  have hw : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
  have hpow : w^n = u^n := by
    rw [← exp_nat_mul]
    have : (n : ℂ) * (x * I) = ((u^n).arg : ℂ) * I := by
      unfold x
      push_cast
      field_simp
    rw [this]
    simpa [norm_pow, hu] using norm_mul_exp_arg_mul_I (u^n)
  let η := rootsOfUnity.mkOfPowEq (u / w) (n := n) (by
    rw [div_pow, ← hpow, div_self (pow_ne_zero _ (exp_ne_zero _))])
  have hex : (primitiveRoots n qbar).Nonempty := by
    simpa [Finset.Nonempty, mem_primitiveRoots (NeZero.pos n)] using
      HasEnoughRootsOfUnity.exists_primitiveRoot qbar n
  refine ⟨(rootsOfUnityEquivOfPrimitiveRoots σ.injective hex).symm η, ?_⟩
  rw [rootsOfUnityEquivOfPrimitiveRoots_symm_apply σ.injective hex η,
    rootsOfUnity.coe_mkOfPowEq, dist_eq_norm,
    show u - u / w = u / w * (w - 1) by
      rw [mul_sub, mul_one, div_mul_cancel₀ _ (exp_ne_zero _)],
    norm_mul, norm_div, hu, hw, div_one, one_mul]
  rw [show w = exp (I * x) by rw [mul_comm]]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  simp [x]
  exact div_le_div_of_nonneg_right (abs_arg_le_pi _) (by positivity)


open Complex in
lemma decomp {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = z := by
  let e := exp (z.arg * I)
  let w := exp (Real.arccos (‖z‖/2) * I)
  have he : ‖e‖ = 1 := norm_exp_ofReal_mul_I _
  have hw : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
  refine ⟨w * e, (starRingEnd ℂ) w * e, by simp [he, hw],
    by simp [he, hw], ?_⟩
  rw [← add_mul, add_conj, exp_ofReal_mul_I_re,
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith), mul_div_cancel₀ _ (by norm_num)]
  exact norm_mul_exp_arg_mul_I _

abbrev Pair (n : ℕ) := rootsOfUnity n qbar × rootsOfUnity n qbar

variable {d n M : ℕ}

def offset (M : ℕ) (p : Pair n) : qbar := M * ((p.1.val : qbar) + (p.2.val : qbar))

lemma one_dim [NeZero n] (σ : qbar →+* ℂ) (hM : 1 ≤ M)
    (ξ : qbar) (hξ : IsOfFinOrder ξ) (z : ℂ) (hz : ‖z‖ ≤ M) :
    ∃ p : Pair n, dist z (σ (ξ + offset M p)) ≤ (M * 2 * Real.pi) / n := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hd : ‖(z - σ ξ) / M‖ ≤ 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    have hx : ‖σ ξ‖ = 1 := (σ.toMonoidHom.isOfFinOrder hξ).norm_eq_one
    linarith [norm_sub_le z (σ ξ)]
  obtain ⟨u, v, hu, hv, e⟩ := decomp hd
  obtain ⟨ζ, hζ⟩ := circle σ hu n
  obtain ⟨η, hη⟩ := circle σ hv n
  refine ⟨(ζ, η), ?_⟩
  rw [map_add, dist_eq_norm, ← sub_sub, ← mul_div_cancel₀ (z - σ ξ)
    (show (M:ℂ) ≠ 0 by exact_mod_cast Nat.ne_zero_of_lt hM),
    ← e]
  simp only [offset, map_mul, map_natCast, map_add]

  rw [← mul_sub, norm_mul, Complex.norm_natCast, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left ((dist_add_add_le ..).trans (add_le_add hζ hη))
    (by positivity)).trans_eq (by ring)

abbrev Index (d n : ℕ) := Fin d → Pair n

def points (M : ℕ) (ξ : Fin d → qbar) (p : Index d n) : Fin d → qbar :=
  ξ + offset M ∘ p

local instance [NeZero n] : Fintype (rootsOfUnity n qbar) := Fintype.ofFinite _

lemma card [NeZero n] : Fintype.card (Index d n) = n^(2*d) := by
  unfold Index Pair
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ← Nat.card_eq_fintype_card,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity, pow_mul, sq]

lemma net [NeZero n] (σ : qbar →+* ℂ) (hM : 1 ≤ M)
    (ξ : Fin d → qbar) (hξ : ∀ i, IsOfFinOrder (ξ i))
    (z : Fin d → ℂ) (hz : ‖z‖ ≤ M) :
    ∃ p : Index d n, dist z (σ ∘ points M ξ p) ≤ (M * 2 * Real.pi) / n := by
  choose p hp using fun i =>
    one_dim (n := n) σ hM _ (hξ i) (z i) ((norm_le_pi_norm z i).trans hz)
  exact ⟨p, (dist_pi_le_iff (by positivity)).mpr hp⟩

variable {δ : ℝ}

def volBound (d M : ℕ) : ℝ :=
  (M * 2 * Real.pi)^(2*d) * volume.real (ball (0 : Fin d → ℂ) 1)

lemma volBound_pos (hM : 1 ≤ M) : 0 < volBound d M := by
  have : 0 < M := hM
  unfold volBound
  exact mul_pos (by positivity) (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne)

lemma hits (hδ : 0 < δ) (hM : 1 ≤ M)
    (U : Set (Fin d → ℂ)) (E : Set (Fin d → ℂ)) (hm : MeasurableSet E)
    (hv : δ ≤ volume.real E)
    (hb : ∀ z ∈ E, ‖z‖ ≤ M ∧ z ∈ interior U) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (σ : qbar →+* ℂ) (ξ : Fin d → qbar),
      (∀ i, IsOfFinOrder (ξ i)) →
      δ / 2 / volBound d M * Fintype.card (Index d n) ≤
        ∑ p : Index d n, (if σ ∘ points M ξ p ∈ U then 1 else 0 : ℝ) := by
  have h : ENNReal.ofReal (δ / 2) < volume E :=
    (ENNReal.ofReal_lt_ofReal_iff (hδ.trans_le hv)).mpr
      ((half_lt_self hδ).trans_le hv) |>.trans_le ENNReal.ofReal_toReal_le
  obtain ⟨K, hKE, hK, hmass⟩ := hm.exists_lt_isCompact h
  have hmK := ENNReal.toReal_mono hK.measure_lt_top.ne hmass.le
  rw [ENNReal.toReal_ofReal (by positivity)] at hmK
  obtain ⟨ε, hε, hU⟩ := hK.exists_cthickening_subset_open isOpen_interior
    (fun z hz => (hb z (hKE hz)).2)

  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (M * 2 * Real.pi)).eventually
    (ge_mem_nhds hε)] with n hn hpos σ ξ hξ
  let r := (M * 2 * Real.pi) / n
  have hr : 0 ≤ r := by unfold r; positivity
  let s := Finset.univ.filter (fun p : Index d n => σ ∘ points M ξ p ∈ U)
  let B (p : Index d n) := closedBall (σ ∘ points M ξ p) r
  have hc : K ⊆ ⋃ p ∈ s, B p := by
    intro z hz
    obtain ⟨p, hp⟩ := net (n := n) σ hM ξ hξ z (hb z (hKE hz)).1
    refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      interior_subset (hU ?_)⟩, hp⟩
    exact mem_cthickening_of_dist_le _ _ _ _ hz ((dist_comm ..).trans_le (hp.trans hn))
  have hf : volume (⋃ p ∈ s, B p) ≠ ⊤ :=
    (measure_biUnion_lt_top s.finite_toSet (fun _ _ => measure_closedBall_lt_top)).ne
  have hall := hmK.trans ((measureReal_mono hc hf).trans (measureReal_biUnion_finset_le _ _))
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  have hvB (p) : volume.real (B p) = volBound d M / n^(2*d) := by
    rw [Measure.addHaar_real_closedBall volume _ hr, hd]
    rw [show r = _ / (n:ℝ) from rfl, div_pow]
    unfold volBound
    ring

  simp only [hvB, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc] at hall
  rw [Finset.sum_boole, card, Nat.cast_pow, div_mul_eq_mul_div, div_le_iff₀ (volBound_pos hM)]
  have : 0 < n := NeZero.pos n
  exact (le_div_iff₀ (by positivity)).mp hall

open MvPolynomial Arith Emb

lemma dense [NeZero n] (P : MvPolynomial (Fin d) qbar)
    (h : ∀ ξ, (∀ i, IsOfFinOrder (ξ i)) →
      ∃ p : Index d n, eval (points M ξ p) P = 0) :
    P = 0 := by
  let Q (p : Index d n) := eval₂ C (fun i => X i + C (offset M (p i))) P
  have e ξ p : eval ξ (Q p) = eval (points M ξ p) P := by
    simp [Q, eval₂_comp_left, Function.comp_def, points, Pi.add_def,
      show (eval ξ).comp C = RingHom.id _ by ext; simp]
  have hz : ∏ p, Q p = 0 := by
    apply funext_set _ (fun _ => infinite_roots qbar)
    intro ξ hξ
    obtain ⟨p, hp⟩ := h ξ fun i => hξ i trivial
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ p) ((e ξ p).trans hp)
  obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.mp hz
  refine MvPolynomial.funext fun x => ?_
  simpa [hp, points] using (e (x - offset M ∘ p) p).symm

lemma height [NeZero n] (ξ : Fin d → qbar) (hξ : ∀ i, IsOfFinOrder (ξ i))
    (p : Index d n) : affineHeight (points M ξ p) ≤ 2*M := by
  have h (ζ : rootsOfUnity n qbar) : IsOfFinOrder (ζ.val : qbar) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, NeZero.pos n, by simpa using congrArg Units.val (mem_rootsOfUnity _ _ |>.mp ζ.2)⟩
  apply affineHeight_le_of_integral (by positivity)

  · intro i
    exact (isIntegral_root (hξ i)).add ((isIntegral_natCast M).mul
      ((isIntegral_root (h _)).add (isIntegral_root (h _))))
  · intro σ i
    have hz {x} (hx : IsOfFinOrder x) : ‖σ x‖ = 1 :=
      (σ.toMonoidHom.isOfFinOrder hx).norm_eq_one
    simp only [points, Pi.add_apply, Function.comp_apply, offset,
      map_add, map_mul, map_natCast]
    refine (norm_add_le ..).trans (le_trans ?_ (Real.add_one_le_exp _))
    rw [hz (hξ i), norm_mul, Complex.norm_natCast, add_comm, mul_comm 2]
    gcongr
    exact (norm_add_le ..).trans (by rw [hz (h _), hz (h _)]; norm_num)

lemma average {ι : Type} [Fintype ι] [Nonempty ι] {ρ : ℝ}
    (p : ι → (qbar →+* ℂ) → Prop)
    (h : ∀ σ, ρ * Fintype.card ι ≤ ∑ i, (if p i σ then 1 else 0 : ℝ)) :
    ∃ i, Many none ρ (p i) := by
  unfold Many
  refine (Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => ρ) ?_).imp
    fun _ hi => hi.2
  rw [← map_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  refine (localMean_mem_Icc (b := Fintype.card ι) ?_).1
  intro σ
  rw [Finset.sum_apply]
  refine ⟨h _, ?_⟩
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_univ _

/-- Uniform positive proportion, bounded height and Zariski density. -/
public theorem specialize (d : ℕ) (R : ℝ) (hδ : 0 < δ) :
    ∃ ρ H : ℝ, 0 < ρ ∧ ∀ U : (qbar →+* ℂ) → Set (Fin d → ℂ),
    (Set.range U).Finite →
    (∀ σ, ∃ E, MeasurableSet E ∧ δ ≤ volume.real E ∧
      ∀ z ∈ E, ‖z‖ ≤ R ∧ z ∈ interior (U σ)) →
    ∀ P : MvPolynomial (Fin d) qbar,
      (∀ a, affineHeight a ≤ H → (Many none ρ fun σ => σ ∘ a ∈ U σ) → eval a P = 0) →
      P = 0 := by
  obtain ⟨M, hM'⟩ := exists_nat_gt (max 0 R)
  have hM : 1 ≤ M := by
    have : (0:ℝ) < M := lt_of_le_of_lt (le_max_left ..) hM'
    change 0 < M
    exact_mod_cast this
  let ρ := δ / 2 / volBound d M
  refine ⟨ρ, 2*M, div_pos (by positivity) (volBound_pos hM), ?_⟩
  intro U hf h P hz
  have hall : ∀ᶠ n in atTop, ∀ V ∈ Set.range U,
      ∀ [NeZero n] (σ : qbar →+* ℂ) (ξ : Fin d → qbar),
      (∀ i, IsOfFinOrder (ξ i)) →
      ρ * Fintype.card (Index d n) ≤
        ∑ p : Index d n, (if σ ∘ points M ξ p ∈ V then 1 else 0 : ℝ) := by
    apply (eventually_all_finite hf).mpr
    rintro _ ⟨σ, rfl⟩
    obtain ⟨E, hm, hv, hb⟩ := h σ
    exact hits hδ hM _ E hm hv fun z hz =>
      ⟨(hb z hz).1.trans ((le_max_right ..).trans hM'.le), (hb z hz).2⟩
  obtain ⟨n, hn, hall⟩ := ((eventually_gt_atTop 0).and hall).exists
  have : NeZero n := ⟨hn.ne'⟩
  refine dense (n := n) (M := M) P fun ξ hξ => ?_
  obtain ⟨p, hp⟩ := average (ρ := ρ) (fun (p : Index d n) σ => σ ∘ points M ξ p ∈ U σ)
    (fun σ => hall (U σ) ⟨_, rfl⟩ σ ξ hξ)
  exact ⟨p, hz _ (height ξ hξ p) hp⟩

end Grid
end OAI.NumberTheory.Transcendence.Exponential.Transfer
