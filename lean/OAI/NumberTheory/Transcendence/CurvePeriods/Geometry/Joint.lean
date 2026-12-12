module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Height
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Cost
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Escape

/-! # From products to bounds for generic points

Equivalence of the joint subspace property and the generic bounds.
Also a semistable failure witness for use upstream.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

variable [Fintype d] [Fintype e] {E : LocalCoeff S}

omit [NumberField K] in
lemma card_pos_of_vector {x : d → K} (hx : x ≠ 0) : 0 < Fintype.card d := by
  by_contra! hc
  exact hx (funext fun i => False.elim (hc.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩)))

namespace BasisSystem
variable (B : BasisSystem S d)

/-- The normalized local penalty (-log of the factor)
for each test. -/
def penalty (x : d → K) (j : S × d) : ℝ :=
  j.1.val.weight * (log (supNormAt j.1.val x) -
    log ‖(B.toTest.test j.1).row j.2 x‖)

def total (x : d → K) : ℝ := ∑ j, B.penalty x j

def Regular (x : d → K) : Prop :=
  x ≠ 0 ∧ ∀ v (i : d), (B.toTest.test v).row i x ≠ 0

lemma eventually_regular {X : Type} {l : Filter X} {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (h : Escapes K x l) :
    ∀ᶠ n in l, B.Regular (x n) := by
  refine hx.and (eventually_all.mpr fun v => eventually_all.mpr fun i => h.eval_ne ?_)
  have hli : LinearIndependent v.val.Completion (B.toTest.test v).row := by
    rw [← Tests.matrix_li_iff]
    change LinearIndependent _ (Tests.ofMatrix K _ _).matrix.row
    rw [Tests.matrix_ofMatrix]
    exact B.li v
  exact hli.ne_zero i


variable {B} {x : d → K}

lemma testProduct_eq (hx : B.Regular x) :
    testProduct B.matrix x = exp (-B.total x) := by
  rw [testProduct, total, Fintype.sum_prod_type, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr : (B.toTest.test v).row i x =
      (B.matrix v).mulVec (fun j => algebraMap K _ (x j)) i :=
    Tests.ofMatrix_apply _ _ _ _
  have hp := norm_pos_iff.mpr (hx.2 v i)
  have hs := supNormAt_pos v.val hx.1
  rw [← hr, rpow_def_of_pos (div_pos hp hs), log_div hp.ne' hs.ne',
    penalty, ← mul_neg, neg_sub, mul_comm]

lemma penalty_smul (hx : B.Regular x) {a : K} (ha : a ≠ 0) :
    B.penalty (a • x) = B.penalty x := by
  funext j
  have hne : j.1.val.abv a ≠ 0 := by simpa using ha
  rw [penalty, penalty, supNormAt_smul, log_mul hne (supNormAt_pos _ hx.1).ne',
    map_smul, Algebra.smul_def, norm_mul, Place.norm_algebraMap,
    log_mul hne (norm_ne_zero_iff.mpr (hx.2 _ _)), add_sub_add_left_eq_sub]
lemma total_dim_one (hd : ¬ 2 ≤ Fintype.card d) (hx : B.Regular x)
    {y} (hy : y ≠ 0) : B.total y = B.total x := by
  have hpos := card_pos_of_vector hx.1
  have hdim : finrank K (d → K) = 1 := by rw [finrank_fintype_fun_eq_card]; omega
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hx.1 y
  have ha : a ≠ 0 := by rintro rfl; exact hy (zero_smul ..)
  rw [total, total, penalty_smul hx ha]

lemma total_le (h : JointSubspace S E) (hB : B.toTest.DefinedOver E)
    {X : Type} {l : Filter X} [l.NeBot] {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (hesc : Escapes K x l) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n in l, B.total (x n) ≤
      (Fintype.card d + ε) * projHt (x n) + C := by
  have hr := B.eventually_regular hx hesc
  by_cases hd : 2 ≤ Fintype.card d
  · obtain ⟨u,hu,hh⟩ := h d hd B.matrix B.li (B.definedOver_iff.mp hB) ε hε
    refine ⟨0,?_⟩
    filter_upwards [hr, hesc.avoids u hu] with n hr hn
    rw [add_zero]
    by_contra! hc
    obtain ⟨W,hW,hw⟩ := hh (x n) hr.1
      (by rw [testProduct_eq hr, neg_mul, exp_lt_exp, neg_lt_neg_iff]; exact hc)
    exact hn W hW hw
  · obtain ⟨i,hi⟩ := hr.exists
    refine ⟨B.total (x i),?_⟩
    filter_upwards [hx] with n hn
    rw [total_dim_one hd hi hn]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (projHt_nonneg _))

variable (B)

lemma penalty_bdd : ∃ C : ℝ, ∀ x, B.Regular x → ∀ j, -C ≤ B.penalty x j := by
  choose c hc using fun j : S × d =>
    (Tests.coords_spans K j.1.val.Completion d).bound 0 ((B.toTest.test j.1).row j.2)
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => j.1.val.weight * c j).bddAbove
  refine ⟨C,fun x hx j => le_trans (neg_le_neg (hC ⟨j,rfl⟩)) ?_⟩
  have hs := supNormAt_pos j.1.val hx.1
  have h := hc j x
  simp_rw [Tests.mag_coords, Place.norm_algebraMap] at h
  have hl := log_le_log (norm_pos_iff.mpr (hx.2 _ _))
    (show _ ≤ exp (c j) * supNormAt j.1.val x from h)
  rw [log_mul (exp_ne_zero _) hs.ne', log_exp] at hl
  rw [penalty, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) j.1.val.weight_pos.le

variable {B}

/-- Max-norm dictionary: scaled weight bounded by penalty up to
a local loss L iff that loss covers weighted log norm change. -/
lemma penalty_loc (hx : B.Regular x) (t : ℝ) (v : S) (L : ℝ) :
    (∀ i, v.val.weight * B.wt v i * t ≤ B.penalty x (v,i) + v.val.weight * L) ↔
      log ((B.toTest.test v).mag t x) - log (supNormAt v.val x) ≤ L := by
  rw [sub_le_iff_le_add,
    log_le_iff_le_exp ((B.toTest.spans v).mag_pos t hx.1), Tests.mag_le_exp]
  refine forall_congr' fun (i : d) => ?_
  change
    (v.val.weight * (B.toTest.test v).wt i * t ≤
      v.val.weight * (log (supNormAt v.val x) - log ‖(B.toTest.test v).row i x‖) +
        v.val.weight * L) ↔ _
  rw [mul_assoc, ← mul_add, mul_le_mul_iff_right₀ v.val.weight_pos,
    ← log_le_iff_le_exp (norm_pos_iff.mpr (hx.2 v i))]
  constructor <;> intro h <;> linarith

lemma cost_j : B.toTest.cost ⊤ = ∑ j : S × d, j.1.val.weight * B.wt j.1 j.2 := by
  rw [B.cost, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]

lemma cost_le_total (hx : B.Regular x) (t : ℝ) :
    B.toTest.cost ⊤ * t ≤ B.total x + Fintype.card d * (B.toTest.ht t x - projHt x) := by
  rw [B.cost, Finset.sum_mul, total, Fintype.sum_prod_type,
    TestSystem.ht_sub_projHt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (penalty_loc hx t v _).mpr le_rfl i

lemma ht_le_proj (hx : B.Regular x) (t : ℝ)
    (h : ∀ j : S × d, j.1.val.weight * B.wt j.1 j.2 * t ≤ B.penalty x j) :
    B.toTest.ht t x ≤ projHt x := by
  rw [← sub_nonpos, TestSystem.ht_sub_projHt]
  refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos v.val.weight_pos.le ?_
  exact (penalty_loc hx t v 0).mp (fun i => by rw [mul_zero, add_zero]; exact h (v,i))

/-! ## Joint implies generic -/

lemma generic (h : JointSubspace S E) (hB : B.toTest.DefinedOver E) :
    B.toTest.Generic := by
  intro t ht x hx hesc s hs
  obtain ⟨i,hi⟩ := hx.exists
  have hd : (0:ℝ) < Fintype.card d := by exact_mod_cast card_pos_of_vector hi
  rw [lt_div_iff₀' hd] at hs
  obtain ⟨D,_,hD⟩ := B.toTest.ht_compare_linear
  obtain ⟨ε,hε,hgap⟩ : ∃ ε : ℝ, 0 < ε ∧
      Fintype.card d * s + ε * (s + D) < B.toTest.cost ⊤ := by
    have ht' : Tendsto (fun z => Fintype.card d * s + z * (s + D)) (𝓝[>] 0)
        (𝓝 (Fintype.card d * s)) := by
      have hc : Continuous (fun z => Fintype.card d * s + z * (s + D)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    exact (eventually_mem_nhdsWithin.and (ht'.eventually (gt_mem_nhds hs))).exists
  obtain ⟨C,hC⟩ := total_le h hB hx hesc ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1), B.eventually_regular hx hesc,
    hC, ht.eventually (eventually_add_lt_slope hgap C)] with n ht' hr hC hlt
  rw [le_div_iff₀ (zero_lt_one.trans_le ht')]
  by_contra! hc
  have hproj := (abs_sub_le_iff.mp (hD _ ht' (x n))).2
  have hps : projHt (x n) ≤ (s + D) * t n := by rw [add_mul]; linarith
  linarith only [hlt, hC, cost_le_total hr (t n),
    mul_le_mul_of_nonneg_left hps hε.le, mul_le_mul_of_nonneg_left hc.le hd.le]

/-! ## Generic implies joint -/

/-- Given vectors of gains bounded below, with total tending to infinity,
we can fix lower bounds for the relative gains, summing to nearly one,
holding on a subsequence. -/
private lemma shares {J : Type} [Fintype J] (p : ℕ → J → ℝ)
    (t : ℕ → ℝ) (hsum : ∀ n, ∑ j, p n j = t n) (ht : Tendsto t atTop atTop)
    (C : ℝ) (h : ∀ᶠ n in atTop, ∀ j, -C ≤ p n j)
    {r : ℝ} (hr : r < 1) :
    ∃ a : J → ℝ, r < ∑ j, a j ∧ ∃ᶠ n in atTop, ∀ j, a j * t n ≤ p n j := by
  let f (n : ℕ) (j : J) := p n j / t n
  have hf (n) (hn : 0 < t n) : ∑ j, f n j = 1 := by
    simp_rw [f, ← Finset.sum_div, hsum, div_self hn.ne']
  have hbox : ∀ᶠ n in atTop, f n ∈
      Set.Icc (fun _ => -1) (fun _ => (Fintype.card J:ℝ)) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_ge_atTop C), h] with n hp hc h
    have hl (j) : -1 ≤ f n j := by
      unfold f
      rw [le_div_iff₀ hp, neg_one_mul]
      exact (neg_le_neg hc).trans (h j)
    refine ⟨hl,fun j => ?_⟩
    have hj := Finset.single_le_sum (f := fun i => 1 + f n i)
      (fun i _ => by linarith [hl i]) (Finset.mem_univ j)
    rw [Finset.sum_add_distrib, hf n hp, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hj
    linarith
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq' hbox.frequently
  have e : ∑ j, a j = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => tendsto_pi_nhds.mp ha j))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn
    exact (hf (φ n) hn).symm
  have hl : Tendsto (fun δ => ∑ j, (a j - δ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ => ∑ j, (a j - δ)) := by fun_prop
    simpa only [sub_zero, e] using
      ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ r < ∑ j, (a j - δ) :=
    (eventually_mem_nhdsWithin.and (hl.eventually (lt_mem_nhds hr))).exists
  refine ⟨fun j => a j - δ,hδ', hφ.tendsto_atTop.frequently
    (Eventually.frequently (eventually_all.mpr (fun j => ?_)))⟩
  filter_upwards [(tendsto_pi_nhds.mp ha j).eventually (lt_mem_nhds (sub_lt_self _ hδ)),
    (ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn ht'
  exact (le_div_iff₀ ht').mp hn.le

lemma no_escaping_violations (gen : AllGeneric E) (hB : B.toTest.DefinedOver E)
    (hd : 2 ≤ Fintype.card d) (ε : ℝ) (hε : 0 < ε) {x : ℕ → d → K}
    (hx : ∀ᶠ n in atTop, x n ≠ 0) (hesc : Escapes K x atTop)
    (hv : ∀ n, testProduct B.matrix (x n) <
      exp ((-(Fintype.card d + ε)) * projHt (x n))) : False := by
  let t n := B.total (x n)
  have hr := B.eventually_regular hx hesc
  have hl : ∀ᶠ n in atTop, (Fintype.card d + ε) * projHt (x n) < t n := by
    filter_upwards [hr] with n hn
    specialize hv n
    rwa [testProduct_eq hn, neg_mul, exp_lt_exp, neg_lt_neg_iff] at hv
  have hd' : (0:ℝ) < Fintype.card d := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hd
  have hp := add_pos hd' hε
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono' _ (hl.mono (fun _ hh => hh.le))
      ((hesc.tendsto_projHt hd).const_mul_atTop hp)
  obtain ⟨C,hC⟩ := B.penalty_bdd
  obtain ⟨a,ha,hf⟩ := shares (fun n => B.penalty (x n)) t (fun _ => rfl) ht C
    (hr.mono fun _ hn => hC _ hn) ((div_lt_one hp).mpr (lt_add_of_pos_right _ hε))
  let B' := {B with wt := fun v i => a (v,i) / v.val.weight}
  have hw (j : S × d) : j.1.val.weight * B'.wt j.1 j.2 = a j :=
    mul_div_cancel₀ _ j.1.val.weight_pos.ne'
  have hs : 1 / (Fintype.card d + ε) < B'.toTest.cost ⊤ / Fintype.card d := by
    rw [lt_div_iff₀' hd', ← mul_div_assoc, mul_one, cost_j]
    simpa only [hw] using ha
  have hg := gen d B'.toTest (show B'.toTest.DefinedOver E from hB) t ht x hx hesc _ hs
  obtain ⟨n,hf,hg,hr,hl,hn⟩ :=
    (hf.and_eventually (hg.and (hr.and (hl.and (ht.eventually (eventually_gt_atTop 0)))))).exists
  rw [le_div_iff₀' hn, ← mul_div_assoc, mul_one] at hg
  have hu : B'.toTest.ht (t n) (x n) ≤ projHt (x n) := by
    refine ht_le_proj (B := B') hr (t n) (fun j => ?_)
    rw [hw]
    exact hf j
  exact hl.not_ge ((div_le_iff₀' hp).mp (hg.trans hu))
end BasisSystem

lemma AllGeneric.joint (gen : AllGeneric E) : JointSubspace S E := by
  intro d _ hd M hM hE ε hε
  by_contra! hc
  have : Countable K := (finBasis ℚ K).equivFun.injective.countable
  obtain ⟨x,hesc,hx⟩ := exists_escaping_seq K (fun _ x => x ≠ 0 ∧
    testProduct M x < exp ((-(Fintype.card d + ε)) * projHt x))
    (fun _ u hu => by
      obtain ⟨x,hx0,hv,ha⟩ := hc u hu
      exact ⟨x,⟨hx0,hv⟩,ha⟩)
  let B : BasisSystem S d := ⟨M, fun _ _ => 0, hM⟩
  exact BasisSystem.no_escaping_violations gen (B.definedOver_iff.mpr hE) hd ε hε
    (Eventually.of_forall (fun n => (hx n).1)) hesc (fun n => (hx n).2)

/-- Lower bound on product with constant, all dimensions, on escaping sequences. -/
lemma JointSubspace.escaping (h : JointSubspace S E)
    (M : ∀ v : S, Matrix d d v.val.Completion)
    (hM : ∀ v : S, LinearIndependent v.val.Completion (M v).row)
    (hE : ∀ v i j, M v i j ∈ E v)
    {X : Type} {l : Filter X} [l.NeBot] {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (hesc : Escapes K x l) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l,
      c * exp ((-(Fintype.card d + ε)) * projHt (x n)) ≤ testProduct M (x n) := by
  let B : BasisSystem S d := ⟨M, fun _ _ => 0, hM⟩
  obtain ⟨C,hC⟩ := BasisSystem.total_le h (B.definedOver_iff.mpr hE) hx hesc ε hε
  refine ⟨exp (-C), exp_pos _, ?_⟩
  filter_upwards [hC, B.eventually_regular hx hesc] with n hn hr
  change _ ≤ testProduct B.matrix _
  rw [BasisSystem.testProduct_eq hr, ← exp_add, exp_le_exp, neg_mul]
  linarith

/-! ## Transfer and descent -/

namespace TestSystem
variable {A : TestSystem S d} {B : TestSystem S e}

def average (A : TestSystem S d) : ℝ :=
  A.cost ⊤ / Fintype.card d

lemma Generic.of_map {f : (d → K) →ₗ[K] (e → K)} (h : B.Generic)
    (hf : A.Pulls B f) (hsurj : Function.Surjective f)
    (hne : f ≠ 0 ∨ Function.Injective f) (hav : A.average ≤ B.average) :
    A.Generic := by
  intro t ht x hx hesc s hs
  have hfne : ∀ᶠ n in atTop, f (x n) ≠ 0 := by
    rcases hne with hne|hinj
    · exact hesc.eval_ne hne
    · exact hx.mono fun _ hn he => hn (hinj (he.trans (map_zero f).symm))
  obtain ⟨a,hsa,ha⟩ := exists_between ((show s < A.average from hs).trans_le hav)
  obtain ⟨C,hC⟩ := hf.ht_le
  have hg := h t ht _ hfne (hesc.map hsurj) a ha
  filter_upwards [hfne, hg, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_add_lt_slope hsa C)] with n hfne hn hp hlt
  rw [le_div_iff₀ hp] at hn ⊢
  exact le_of_add_le_add_right ((hlt.le.trans hn).trans (hC _ hp.le _ hfne))

lemma Generic.of_equiv {A' : TestSystem S d} (h : A'.Generic)
    (hf : A.Pulls A' LinearMap.id) (hg : A'.Pulls A LinearMap.id) :
    A.Generic :=
  h.of_map hf Function.surjective_id (.inr Function.injective_id)
    (by unfold average; rw [hf.cost_eq hg])

def Semistable (A : TestSystem S d) : Prop :=
  ∀ U : Submodule K (d → K), A.average * finrank K U ≤ A.cost U

lemma failure_sequence (h : ¬ A.Generic) :
    ∃ (t : ℕ → ℝ) (x : ℕ → d → K) (s : ℝ), s < A.average ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, A.ht (t n) (x n) ≤ s * t n) := by
  unfold Generic at h
  simp only [not_forall, not_eventually] at h
  obtain ⟨t,ht,x,hx,hesc,s,hs,hf⟩ := h
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (hf.and_eventually
    (hx.and (ht.eventually (eventually_gt_atTop 0))))
  exact ⟨_, _, s, hs, ht.comp hφ.tendsto_atTop, hesc.comp hφ.tendsto_atTop,
    fun n => (hh n).2.1, fun n => ((div_lt_iff₀ (hh n).2.2).mp (not_le.mp (hh n).1)).le⟩
lemma descent (hA : A.DefinedOver E) (h : ¬ A.Generic) (hns : ¬ A.Semistable) :
    ∃ (e : Type) (_ : Fintype e) (B : TestSystem S e),
      Fintype.card e < Fintype.card d ∧ B.DefinedOver E ∧ ¬ B.Generic := by
  obtain ⟨_,_,_,_,_,_,hx,_⟩ := failure_sequence h
  have hd := card_pos_of_vector (hx 0)
  have hd' : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have he : A.average * Fintype.card d = A.cost ⊤ := div_mul_cancel₀ _ hd'
  obtain ⟨U,hU⟩ := not_forall.mp hns
  have hbot : U ≠ ⊥ := by rintro rfl; simp [cost_bot] at hU
  have htop : U ≠ ⊤ := by
    rintro rfl
    rw [finrank_top, finrank_fintype_fun_eq_card, he] at hU
    exact hU le_rfl
  let b := (finBasis K ((d → K) ⧸ U)).equivFun
  let f := b.toLinearMap.comp U.mkQ
  have hk : LinearMap.ker f = U := by
    unfold f
    rw [LinearMap.ker_comp_of_ker_eq_bot _ b.ker, Submodule.ker_mkQ]
  have hf : Function.Surjective f := b.surjective.comp U.mkQ_surjective
  have hne : f ≠ 0 := by
    intro he
    apply htop
    rw [← hk, he, LinearMap.ker_zero]
  obtain ⟨B,hB,hp,hcost⟩ := exists_quotient hA hf
  rw [hk] at hcost
  have heq := U.finrank_quotient_add_finrank
  have hlt := Submodule.finrank_lt htop
  rw [finrank_fintype_fun_eq_card] at heq hlt
  have hupos : 0 < finrank K U := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  refine ⟨_,_,B,by rw [Fintype.card_fin]; omega,hB,fun hg =>
    h (hg.of_map hp hf (.inl hne) ?_)⟩
  have hqpos : (0:ℝ) < finrank K ((d → K) ⧸ U) := by exact_mod_cast (show 0 < _ by omega)
  rw [show B.average = B.cost ⊤ / _ from rfl, Fintype.card_fin, le_div_iff₀ hqpos]
  rw [← heq, Nat.cast_add, mul_add] at he
  linarith only [he, hcost, hU]

end TestSystem

lemma JointSubspace.allGeneric (h : JointSubspace S E) : AllGeneric E := by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  exact (BasisSystem.generic h (hB E hA)).of_equiv hf hg
lemma semistable_witness (E : LocalCoeff S) (h : ¬ JointSubspace S E) :
    ∃ (d : Type) (_ : Fintype d) (B : BasisSystem S d)
      (t : ℕ → ℝ) (x : ℕ → d → K) (s₀ s : ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U : Submodule K (d → K), s * (finrank K U : ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, B.toTest.ht (t n) (x n) ≤ s₀ * t n) := by
  let Bad (n : ℕ) := ∃ (d : Type) (_ : Fintype d) (A : TestSystem S d),
    Fintype.card d = n ∧ A.DefinedOver E ∧ ¬ A.Generic
  have hex : ∃ n, Bad n := by
    by_contra! hc
    apply h
    refine AllGeneric.joint (fun d inst A hA => ?_)
    exact of_not_not (fun hn => hc _ ⟨d,inst,A,rfl,hA,hn⟩)
  obtain ⟨d,inst,A,hnd,hA,hAn⟩ := Nat.find_spec hex
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  specialize hB E hA
  have hBn : ¬ B.toTest.Generic := fun hgen => hAn (hgen.of_equiv hf hg)
  have hss : B.toTest.Semistable := by
    by_contra hc
    obtain ⟨e,inst',C,hlt,hC⟩ := TestSystem.descent hB hBn hc
    rw [hnd] at hlt
    exact Nat.find_min hex hlt ⟨e,inst',C,rfl,hC⟩
  obtain ⟨t,x,s,hs,hseq⟩ := TestSystem.failure_sequence hBn
  exact ⟨d,inst,B,t,x,s,B.toTest.average,hB,hs,hss,hseq⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
