module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Relay

/-! The ideal deposit of a relayed layer; approximating it locally
and on tails. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical
variable [Fintype ι] {i : ι} {A B : ι → LProfile G} {F F' : LProfile G}
variable {u δ : ℝ} {b : Batch ℝ}

omit [T2Space G] [SecondCountableTopology G]
open _root_.MeasureTheory
variable (p : TimeMode G) (i : ι) (A : ι → LProfile G)

def side (i : ι) (A : ι → LProfile G) := ∑ j ∈ univ.erase i, (A j).moment

private def state (p : TimeMode G) (y : TimeGroup G) : ℝ × ℝ × Mat p.dim :=
  (1,scale y,p.S y)

def depositMap : ℝ × ℝ × Mat p.dim →L[ℝ] Border p.dim ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u =>
      (fun j => if j = i then u.1 * (A i).mass - u.2.1 * side i A else 0,
       fun j => (A j).coord p * u.2.2)
    map_add' := by
      intro _ _
      apply Prod.ext
      · ext j; simp; split_ifs <;> ring
      · simp [mul_add]; rfl
    map_smul' := by
      intro _ _
      apply Prod.ext
      · ext j; simp; split_ifs <;> ring
      · simp; rfl
  }

def deposit (F : LProfile G) : Border p.dim ι :=
  depositMap p i A (F.mass,F.moment,F.coord p)

private def ideal (y : TimeGroup G) : Border p.dim ι :=
  depositMap p i A (state p y)

private lemma ideal_cont : Continuous (ideal p i A) :=
  (depositMap p i A).continuous.comp (continuous_const.prodMk
    (continuous_scale.prodMk p.continuous_S))

private lemma ideal_error (F : LProfile G) (v : Border p.dim ι) :
    Integrable (fun y => F y • (v - ideal p i A y)) (kappa G) ∧
      ∫ y, F y • (v - ideal p i A y) ∂kappa G =
        F.mass • v - deposit p i A F := by
  have h₂ : Integrable (fun y => (scale y * F y,F y • p.S y)) (kappa G) :=
    F.integrable_weight.prodMk (F.integrable_smul_S p)
  have he (y) : F y • (v - ideal p i A y) =
      F y • v - depositMap p i A (F y,scale y * F y,F y • p.S y) := by
    rw [smul_sub, ideal, ← map_smul]
    congr 2
    apply Prod.ext
    · exact mul_one _
    · exact Prod.ext (mul_comm ..) rfl
  have h := (depositMap p i A).integrable_comp (F.integrable.prodMk h₂)
  simp_rw [he]
  refine ⟨(F.integrable.smul_const _).sub h,?_⟩
  rw [integral_sub (F.integrable.smul_const v) h, integral_smul_const,
    (depositMap p i A).integral_comp_comm (F.integrable.prodMk h₂),
    integral_pair F.integrable h₂, integral_pair (f := fun y => scale y * F y) F.integrable_weight
      (F.integrable_smul_S p)]
  rfl

private lemma error_bound (v : Border p.dim ι) (hle : F ≤ F')
    {f : TimeGroup G → ℝ} (hf : Integrable f (kappa G))
    (h : ∀ y, (F' y - F y) * ‖v - ideal p i A y‖ ≤ f y) :
    ‖(F'.mass - F.mass) • v - (deposit p i A F' - deposit p i A F)‖ ≤
      ∫ y, f y ∂kappa G := by
  obtain ⟨hF,eF⟩ := ideal_error p i A F v
  obtain ⟨hF',eF'⟩ := ideal_error p i A F' v
  rw [sub_smul, sub_sub_sub_comm, ← eF', ← eF, ← integral_sub hF' hF]
  refine norm_integral_le_of_norm_le hf (Eventually.of_forall fun y => ?_)
  rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hle y))]
  exact h y

lemma tail_bound (v : Border p.dim ι) (F' : LProfile G) {ε : ℝ} (he : 0 < ε) :
    ∃ K, IsCompact K ∧ ∀ F : LProfile G, F ≤ F' → Set.EqOn F.toFun F' K →
      ‖(F'.mass - F.mass) • v - (deposit p i A F' - deposit p i A F)‖ ≤ ε := by
  let K (n : ℕ) := {y : TimeGroup G | |y.1.toAdd| ≤ n}
  have hK (n) : IsCompact (K n) := LProfile.compact_slab _
  let f (y) := ‖F' y • (v - ideal p i A y)‖
  let g (n) := (K n)ᶜ.indicator f
  have hf : Integrable f (kappa G) := (ideal_error p i A F' v).1.norm
  have hg (n) : Integrable (g n) (kappa G) := hf.indicator (measurableSet_le
    (show Measurable (fun y : TimeGroup G => |y.1.toAdd|) by fun_prop) measurable_const).compl
  have ht : Tendsto (fun n => ∫ y, g n y ∂kappa G) atTop (𝓝 0) := by
    rw [← integral_zero (α := TimeGroup G) (μ := kappa G) ℝ]
    refine tendsto_integral_of_dominated_convergence f (fun n => (hg n).1) hf
      (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · by_cases h : y ∈ (K n)ᶜ
      · rw [show g n y = _ from Set.indicator_of_mem h f, Real.norm_of_nonneg (norm_nonneg _)]
      · rw [show g n y = _ from Set.indicator_of_notMem h f,norm_zero]; exact norm_nonneg _
    · apply tendsto_nhds_of_eventually_eq
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop |y.1.toAdd|)] with n hn
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show y ∈ K n from hn)) _
  obtain ⟨n,hn⟩ := (ht.eventually (ge_mem_nhds he)).exists
  refine ⟨_,hK n,fun F hle heq => (error_bound p i A v hle (hg n) ?_).trans hn⟩
  intro y
  unfold g
  by_cases hy : y ∈ (K n)ᶜ
  · rw [Set.indicator_of_mem hy]
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (F'.nonneg y)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (F.nonneg y)) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hy,heq (Set.notMem_compl_iff.mp hy), sub_self, zero_mul]

private lemma kick_limit (y : TimeGroup G) (N : ℕ → ι → LProfile G)
    (hm : ∀ j, Tendsto (fun n => (N n j).mass) atTop (𝓝 0))
    (hn : ∀ j, Tendsto (fun n => (N n j).moment) atTop (𝓝 0)) :
    Tendsto (fun n => kick p i A (fun j => (A j).right y) (fun j => (N n j).right y))
      atTop (𝓝 (ideal p i A y)) := by
  change Tendsto _ _ (𝓝 ((fun j => if j = i then 1 * (A i).mass -
    Real.exp y.1.toAdd * side i A else 0), fun j => (A j).coord p * p.S y))
  unfold kick
  apply Tendsto.prodMk_nhds <;> apply tendsto_pi_nhds.mpr <;> intro j
  · by_cases e : j = i
    · simp only [cost_row,e,↓reduceIte,LProfile.moment_right, ← mul_sum]
      have ht : Tendsto (fun n => ∑ j ∈ univ.erase i, (N n j).moment) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (univ.erase i) (fun j _ => hn j)
      simpa [side] using ((ht.const_mul (Real.exp y.1.toAdd)).const_add (A i).mass).sub_const
        (Real.exp y.1.toAdd * side i A)
    · simpa [cost_row,e] using hm j
  · simp only [LProfile.coord_right]
    exact tendsto_const_nhds

variable {W : LProfile G → Prop}

private lemma choose_near (hw : ExactWaves p W) (ha : ∀ j, W (A j))
    (y : TimeGroup G) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ι → LProfile G,
      dist (kick p i A (fun j => (A j).right y) (fun j => (N j).right y)) (ideal p i A y) < ε ∧
      (∀ j, W (N j)) ∧ (∀ j, (N j).coord p = 0) ∧
      ∃ m, ∀ j, A j ≤ (A j).shave m + N j := by
  choose N hN hz hm hn hp ht using fun (n : ℕ) (j : ι) =>
    hw.slack (ha j) (show 0 < (1:ℝ) / (n+1) by positivity)
  have h₁ := kick_limit p i A y N
    (fun j => squeeze_zero (fun n => (N n j).mass_nonneg) (fun n => (hm n j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun j => squeeze_zero (fun n => (N n j).moment_nonneg) (fun n => (hn n j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,he⟩ := (h₁.eventually (Metric.ball_mem_nhds _ he)).exists
  refine ⟨N n,he,hN n,hz n,Eventually.exists (f := atTop) (eventually_all.mpr fun j => ?_)⟩
  obtain ⟨T,hT⟩ := ht n j
  exact (A j).slack_shave _ (hw.continuous (hN n j)) (hp n j) T (fun z hz => (hT z hz.le).le)

lemma local_deposit (hw : ExactWaves p W) (ha : ∀ j, W (A j))
    (y : TimeGroup G) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 y, ∃ η : ℝ, 0 < η ∧ ∀ F F' : LProfile G, F ≤ F' →
      ∀ Z : LProfile G, Z.Tiny U η → F' ≤ F + Z →
      ∃ B N, (∀ j, Relays p W F F' (A j) (B j) (N j)) ∧
        ‖(F'.mass - F.mass) • kick p i A B N -
          (deposit p i A F' - deposit p i A F)‖ ≤ ε * (F'.mass - F.mass) := by
  obtain ⟨N,hd,hn,hz,m,hN⟩ := choose_near p i A hw ha y he
  let B j := (A j).right y
  let M j := (N j).right y
  let v := kick p i A B M
  obtain ⟨U,hU,η,hη,h⟩ := LProfile.rect_shave_finset m univ A (fun j _ => hw.continuous (ha j))
  let V := {x | x * y⁻¹ ∈ U} ∩ {x | dist v (ideal p i A x) < ε}
  have hV : V ∈ 𝓝 y :=
    inter_mem ((continuous_id'.mul continuous_const).tendsto y
      (show U ∈ 𝓝 (y * y⁻¹) by simpa))
      ((continuous_const.dist (ideal_cont p i A)).tendsto y (gt_mem_nhds hd))
  refine ⟨V,hV,η,hη,fun F F' hf Z ht he' => ⟨B,M,fun j => ?_, ?_⟩⟩
  · have ht' : (Z.right y⁻¹).Tiny U η := by
      intro x hx
      rw [LProfile.right_apply,inv_inv] at hx ⊢
      obtain ⟨⟨hx,_⟩,hx'⟩ := ht _ hx
      exact ⟨by simpa using (show x * y * y⁻¹ ∈ U from hx),hx'⟩
    have hr := (h _ ht' j (mem_univ j)).right y
    rw [show (Z.right y⁻¹).right y = Z by ext; simp [LProfile.right_apply]] at hr
    exact ⟨hw.right (ha j) _,hw.right (hn j) _,by simp [M,hz],
      _,Or.inr ⟨Z,hr,he'⟩,fun _ => hN j _⟩
  · refine (error_bound p i A v hf ((F'.integrable.sub F.integrable).mul_const ε) ?_).trans_eq ?_
    · intro x
      rcases (hf x).eq_or_lt with e|e
      · simp [e]
      · have hx : 0 < Z x := (lt_add_iff_pos_right _).mp (e.trans_le (he' x))
        have hdist : dist v (ideal p i A x) < ε := (ht _ hx).1.2
        rw [dist_eq_norm_sub] at hdist
        exact mul_le_mul_of_nonneg_left hdist.le (sub_nonneg.mpr (hf x))
    · simp only [Pi.sub_apply]
      rw [integral_mul_const,integral_sub F'.integrable F.integrable,mul_comm]
      rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
