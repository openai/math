module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Polygon
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape

/-! # Exterior coordinates for moving minima

For a square system the compound measures exterior coordinates.
Using only the determinant triangle bound, the sum of minima, and
an exchange of one basis vector, we get height estimates in both
directions for exterior coordinates in a minimum basis, to bounded error.

This lets us prove convergence from generic bounds: first for the
first minimum, then by exterior powers for all minima.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge
open Set (powersetCard)

lemma compound_abv_le {L : Type} [Field L] [Algebra K L] {v : Place K}
    {α : AbsoluteValue L ℝ} (hα : IsSeminorm v α) (M : Matrix d e L)
    (r : d → ℝ) (c : e → ℝ) (h : ∀ i j, α (M i j) ≤ exp (r i + c j))
    (k : ℕ) (I : powersetCard d k) (J : powersetCard e k) :
    α (M.compound k I J) ≤ exp ((∑ i ∈ I.val, r i) +
      (∑ j ∈ J.val, c j) + k * arch v (log k)) := by
  rw [Matrix.compound_apply]
  have h' := abv_det_le hα (M.submatrix (enumSub I) (enumSub J))
    (fun i => r (enumSub I i)) (fun j => c (enumSub J j)) (fun i j => h ..)
  rwa [sum_enumSub, sum_enumSub, Fintype.card_fin] at h'

variable [Fintype d]

namespace BasisSystem
variable (B : BasisSystem S d)

def evalMat (v : S) (b : Basis d K (d → K)) : Matrix d d v.val.Completion :=
  B.matrix v * (basisMat b).map (algebraMap K _)


lemma evalMat_apply (v : S) (b : Basis d K (d → K)) (i j : d) :
    B.evalMat v b i j = (B.toTest.test v).row i (b j) :=
  (Tests.ofMatrix_apply (B.matrix v) (B.wt v) i (b j)).symm

lemma mag_eval (v : S) (b : Basis d K (d → K)) (t : ℝ) (j : d) (c : ℝ) :
    B.toTest.mag t v.val (b j) ≤ exp c ↔
      ∀ i, ‖B.evalMat v b i j‖ ≤ exp (-(B.wt v i * t) + c) := by
  rw [TestSystem.mag_marked, Tests.mag_le_exp]
  refine forall_congr' fun (i : d) => ?_
  rw [evalMat_apply, neg_add_eq_sub]
  rfl

lemma evalMat_compound (k : ℕ) (v : S) (b : Basis d K (d → K)) :
    (B.compound k).evalMat v (compoundBasis k b) = (B.evalMat v b).compound k := by
  rw [evalMat, evalMat, matrix_compound, basisMat_compoundBasis,
    Matrix.compound_mul, Matrix.compound_map]

lemma mag_compound (k : ℕ) (t : ℝ) (v : Place K) (b : Basis d K (d → K))
    (c : d → ℝ) (hc : ∀ j, B.toTest.mag t v (b j) ≤ exp (c j)) (J : powersetCard d k) :
    (B.compound k).toTest.mag t v (compoundBasis k b J) ≤
      exp ((∑ j ∈ J.val, c j) + k * arch v (log k)) := by
  by_cases hv : v ∈ S
  · lift v to S using hv
    rw [mag_eval, evalMat_compound]
    intro I
    rw [wt_compound, Finset.sum_mul, ← Finset.sum_neg_distrib, ← add_assoc]
    exact compound_abv_le (α := NormedField.toAbsoluteValue _)
      (isSeminorm_completion v.val) (B.evalMat v b) (fun i => -(B.wt v i * t)) c
      (fun i j => (B.mag_eval ..).mp (hc j) i) k I J
  · simp_rw [TestSystem.mag_unmarked _ _ hv] at hc ⊢
    rw [compoundBasis_apply]
    refine Gauge.sup_le (v := v) (exp_pos _).le fun I => ?_
    have h := compound_abv_le (isSeminorm_abv v) (basisMat b) (fun _ => 0) c
      (fun i j => by rw [zero_add]; exact (le_supNormAt v (b j) i).trans (hc j)) k I J
    rw [Finset.sum_const_zero, zero_add] at h
    exact h
lemma ht_compound (k : ℕ) (t : ℝ) (b : Basis d K (d → K)) (J : powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b J) ≤
      (∑ j ∈ J.val, B.toTest.ht t (b j)) + k * log k := by
  refine ((B.compound k).toTest.hasMean_ht t _).le
    ((hasMean_sum (s := J.val) (fun j _ => B.toTest.hasMean_ht t (b j))).add
      ((hasMean_arch _).const_mul _)) fun v => ?_
  refine (log_le_iff_le_exp ((B.compound k).toTest.mag_pos t v
    ((compoundBasis k b).ne_zero J))).mpr ?_
  exact B.mag_compound k t v b _
    (fun j => (exp_log (B.toTest.mag_pos t v (b.ne_zero j))).ge) J

end BasisSystem

open Finset (univ)

lemma TestSystem.lower_basis (A : TestSystem S d) (t : ℝ) (b : Basis d K (d → K))
    (g : d → ℝ) (h : ∀ i, A.ht t (b i) ≤ g i) (C : ℝ)
    (hs : ∑ i, g i ≤ Gauge.cost (A.mag t) + C)
    (i : d) (x : d → K) (hx : b.repr x i ≠ 0) :
    g i - C ≤ A.ht t x := by
  rw [← det_update] at hx
  obtain ⟨b',hb⟩ := exists_basis_det b hx
  have hcost : Gauge.cost (A.mag t) ≤ ∑ j, A.ht t (b' j) :=
    (A.good t).cost_le_sum_height b'
  have h' : ∑ j ∈ univ.erase i, A.ht t (b' j) ≤ ∑ j ∈ univ.erase i, g j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hb, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    exact h j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs hcost
  have hi : b' i = x := by rw [hb, Function.update_self]
  rw [hi] at hcost
  linarith only [hs, hcost, h']

namespace BasisSystem

variable [MinkowskiLaws.{0,0}] (B : BasisSystem S d) (k : ℕ)

/-- The total of the k-th exterior profile data, with multiplicity,
tracks gauge cost. -/
lemma sum_mu_le_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ e : d ≃ Fin (Fintype.card d),
      ∑ I : powersetCard d k, ∑ i ∈ I.val, B.toTest.minimum t (e i) ≤
        Gauge.cost ((B.compound k).toTest.mag t) + C := by
  obtain ⟨C,hC⟩ := B.toTest.minsum
  obtain ⟨D,hD⟩ := (B.compound k).toTest.gauge_cost
  refine ⟨D + incidenceCard (Fintype.card d) k * C, fun t ht e => ?_⟩
  rw [sum_sum_powersetCard k (fun i => B.toTest.minimum t (e i)),
    e.sum_comp (fun i => B.toTest.minimum t i.val), ← ordinate_eq_fin]
  have h1 := (abs_sub_le_iff.mp (hC t ht)).1
  have h2 := (abs_sub_le_iff.mp (hD t ht)).2
  rw [sub_le_iff_le_add'] at h1 h2
  apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (incidenceCard _ k))).trans
  rw [mul_add, ← mul_assoc, ← cost_compound, ← add_assoc]
  exact add_le_add h2 le_rfl

lemma wedge :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ∀ e b, B.toTest.Minimizes t e b → B.WedgeBounds k C t e b := by
  obtain ⟨D,hD⟩ := B.sum_mu_le_cost k
  let c : ℝ := k * log k
  let E := D + Fintype.card (powersetCard d k) * c
  refine ⟨max c (E-c), fun t ht e b hb => ?_⟩
  let g (I : powersetCard d k) := (∑ i ∈ I.val, B.toTest.minimum t (e i)) + c
  have h (I) : (B.compound k).toTest.ht t (compoundBasis k b I) ≤ g I := by
    unfold g c
    unfold TestSystem.Minimizes at hb
    simp_rw [← hb]
    exact B.ht_compound k t b I
  have hs : ∑ I, g I ≤ Gauge.cost ((B.compound k).toTest.mag t) + E := by
    unfold g E
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← add_assoc]
    exact add_le_add (hD t ht e) le_rfl
  refine ⟨fun I => (h I).trans (add_le_add le_rfl (le_max_left ..)), fun I x hx => ?_⟩
  refine le_trans ?_ ((B.compound k).toTest.lower_basis t _ g h E hs I x hx)
  unfold g
  rw [← sub_sub_eq_add_sub _ E c]
  exact sub_le_sub le_rfl (le_max_right ..)

lemma wedge_min (hk : k ≤ Fintype.card d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C := by
  obtain ⟨C,hC⟩ := B.wedge k
  let e := Fintype.equivFin d
  let I : powersetCard d k := ⟨initialFinset e k, card_initialFinset e hk⟩
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨b,hb⟩ := B.toTest.minimizing t e
  have hw := hC t ht e b hb
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← sum_initialFinset e _ hk]
    exact ((B.compound k).toTest.shortest t ((compoundBasis k b).ne_zero I)).trans
      (hw.upper I)
  · obtain ⟨x,hx,he⟩ := (B.compound k).toTest.exists_min_vector t
      (Fintype.card_pos_iff.mpr ⟨I⟩)
    obtain ⟨J,hJ⟩ : ∃ J, (compoundBasis k b).repr x J ≠ 0 := by
      by_contra! hc
      exact hx ((compoundBasis k b).repr.injective (by rw [map_zero]; ext; apply hc))
    rw [← he, sub_le_comm]
    exact le_trans (sub_le_sub
      (ordinate_le_sum (B.toTest.minimum_mono t) e J.property) le_rfl)
      (hw.lower J x hJ)

end BasisSystem

/-! ## From generic bounds to convergence -/

namespace AllGeneric
open TestSystem

variable [MinkowskiLaws.{0,0}] {E : LocalCoeff S} {A : TestSystem S d}

/-- A profile's first slope dominates average cost in some subspace
(by extracting a generic sequence from shortest vectors). -/
lemma average_le_first (h : AllGeneric E) (hA : A.DefinedOver E) (hd : 0 < Fintype.card d)
    {t α} (hp : A.Profile t α) :
    ∃ U : Submodule K (d → K), 0 < finrank K U ∧ A.cost U / finrank K U ≤ α 0 := by
  choose x hx he using fun n => A.exists_min_vector (t n) hd
  obtain ⟨φ,hφ,U,y,hesc,hy⟩ := escapes_in_subspace K x
  let f := (finBasis K U).equivFun
  let z n := f (y n)
  have hze : Escapes K z atTop := hesc.map (f := f.toLinearMap) f.surjective
  have hi (n) : incl U (z n) = x (φ n) := by
    change U.subtype (f.symm (f (y n))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hy n
  have hz (n) : z n ≠ 0 := by
    intro hc
    exact hx (φ n) (by rw [← hi, hc, map_zero])
  refine ⟨U,?_,?_⟩
  · by_contra! hc
    exact hz 0 (funext fun i => False.elim (Nat.not_lt_zero _ (i.isLt.trans_le hc)))
  · have hp' := hp.comp hφ.tendsto_atTop
    obtain ⟨C,hC⟩ := A.restrict_ht_le U
    refine le_of_forall_lt_imp_le_of_dense fun s hs =>
      slope_le hp'.times (slope_linear hp'.times s) (hp'.tendsto _ hd) C ?_
    have hg := h _ _ (hA.restrict U) _ hp'.times z (Eventually.of_forall hz) hze s
      (by rwa [cost_restrict, Fintype.card_fin])
    filter_upwards [hg, hp'.times.eventually (eventually_gt_atTop 0)] with n hn ht
    rw [le_div_iff₀ ht] at hn
    have hle := hn.trans (hC _ _ (hz n))
    rwa [hi, Function.comp_apply, he] at hle

lemma first_converges (h : AllGeneric E) (hA : A.DefinedOver E) (hd : 0 < Fintype.card d) :
    ∃ a, Tendsto (fun t => A.minimum t 0 / t) atTop (𝓝 a) := by
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β) : α 0 ≤ β 0 := by
    obtain ⟨U,hu,hb⟩ := h.average_le_first hA hd hq
    exact (hp.first_bound U hu).trans hb
  obtain ⟨_,α,hp⟩ := A.exists_profile
  exact ⟨α 0,limit_of_profiles hd fun _ _ hq => le_antisymm (hle hq hp) (hle hp hq)⟩

lemma basis_converges (h : AllGeneric E) (B : BasisSystem S d)
    (hB : B.toTest.DefinedOver E) : B.toTest.Converges := by
  by_contra hc
  obtain ⟨t,u,α,β,k,hp,hq,_,hk,_,hlt⟩ := B.toTest.divergence hc
  have hcard : 0 < Fintype.card (powersetCard d k) :=
    Fintype.card_pos_iff.mpr ⟨⟨_, card_initialFinset (Fintype.equivFin d) hk.le⟩⟩
  obtain ⟨a,ha⟩ := h.first_converges (B.compound_definedOver hB k) hcard
  obtain ⟨C,hC⟩ := B.wedge_min k hk.le
  have he {r γ} (hr : B.toTest.Profile r γ) : a = ordinate γ k :=
    tendsto_nhds_unique (ha.comp hr.times)
      (slope_congr hr.times (hr.ordinate_limit hk.le) C
        ((hr.times.eventually (eventually_ge_atTop 0)).mono fun n hn => hC _ hn))
  exact hlt.ne ((he hp).symm.trans (he hq))

lemma allConverge (h : AllGeneric E) : AllConverge E := by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  exact (h.basis_converges B (hB E hA)).retract _ _ (by simp) hf hg

end AllGeneric
end OAI.NumberTheory.Transcendence.CurvePeriods
