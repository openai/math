module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PDSmooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Approximate cusp differentials by compactly supported forms

Same relative class (i.e. compact support cohomology).
We get pointwise eventual equality on the open and a domination
estimate: bounded on compacta of all charts, up to and including
the cusp.
-/

@[expose] public section
noncomputable section

open TopologicalSpace Filter Topology
open scoped ContDiff MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

open MixedTate.Modular Analytic Form

variable {M : ℕ} (S : CurveModel M)

/-- Approximation sequence. -/
structure Cutoff (f : Forms M) where
  form : ℕ → Form (S.X.pt Qc)
  rep (n) : S.CurveRep (S.cuspClass f) (form n)
  away (n) : S.Away (form n)
  deg (n) : (form n).HasDeg 1
  agree (y : S.Y.pt Qc) : ∀ᶠ n in atTop, (form n).EqAt (S.df f) (S.inc.pt y)
  bound (γ : SL(2, ℤ)) (K : Set ℂ) (hK : IsCompact K) (h : K ⊆ Metric.ball 0 1) :
    ∃ B : ℝ, ∀ n, ∀ t ∈ K, ‖(form n).eval (S.disk γ) t‖ ≤ B

namespace Cutoff

local notation "Xc" => S.X.pt Qc
local notation "Dc" => S.BD.pt Qc
local notation "bd'" => S.bd.an Qc

private lemma chart (x : Xc) : ∃ e : RegChart .hol Xc ℂ, x ∈ e.source := by
  obtain ⟨γ,t,ht,rfl⟩ := S.exists_disk x
  obtain ⟨e,he,h⟩ := (S.diskIso γ ht).exists_chart
  exact ⟨e.symm, by rw [← h]; exact e.map_source he⟩

private lemma detect_point (x : Xc) :
    ∃ a : Xc → ℝ, (∀ t, SmoothAt a t) ∧ (∀ t, a t = 0 ↔ t = x) := by
  obtain ⟨e,hx⟩ := chart S x
  obtain ⟨b,hb,supp,_,rg,eq⟩ := exists_bump (e.open_source.mem_nhds hx)
  refine ⟨fun t => 1 - b t + b t * ‖e t - e x‖^2, fun t => ?_, fun t => ?_⟩
  · apply (regAt_const.sub (hb t)).add
    by_cases hm : t ∈ tsupport b
    · apply (hb t).mul
      have hn : ContDiff ℝ ∞ (fun z : ℂ => ‖z - e x‖^2) :=
        (contDiff_id.sub contDiff_const).norm_sq ℝ
      exact (smoothAt_of_contDiff hn).comp (e.smoothAt (supp hm))
    · refine (regAt_const (c := 0)).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with z hz
      rw [hz,Pi.zero_apply,zero_mul]
  · rw [add_eq_zero_iff_of_nonneg (sub_nonneg.mpr (rg t).2)
      (mul_nonneg (rg t).1 (sq_nonneg _)), sub_eq_zero]
    constructor
    · rintro ⟨hbt,h⟩
      simp only [← hbt, one_mul, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
      exact e.injOn (supp (subset_closure (show b t ≠ 0 by rw [← hbt]; simp))) hx h
    · rintro rfl; simp [eq.self_of_nhds]

private lemma detect_boundary :
    ∃ a : Xc → ℝ, (∀ t, SmoothAt a t) ∧ (∀ t, a t = 0 ↔ t ∈ Set.range bd') := by
  let := Fintype.ofFinite Dc
  choose a h eh using fun i : Dc => detect_point S (bd' i)
  refine ⟨fun t => ∏ i, a i t, fun t => RegAt.prod (fun _ _ => h _ t), fun t => ?_⟩
  simp only [Finset.prod_eq_zero_iff, eh, Finset.mem_univ, true_and]
  exact exists_congr (fun _ => eq_comm)

/-- Extend a germ at each boundary point. -/
private lemma interpolate (F : Dc → Xc → ℂ) (h : ∀ i, SmoothAt (F i) (bd' i)) :
    ∃ G : Xc → ℂ, (∀ t, SmoothAt G t) ∧ ∀ i, G =ᶠ[𝓝 (bd' i)] F i := by
  classical
  let := Fintype.ofFinite Dc
  let except (i : Dc) := bd' '' {j | j ≠ i}
  have ev (i : Dc) :
      {t | SmoothAt (F i) t} ∩ (except i)ᶜ ∈ 𝓝 (bd' i) := by
    apply inter_mem (h i).eventually
    apply ((Set.toFinite _).image bd').isClosed.isOpen_compl.mem_nhds
    rintro ⟨j,ne,e⟩
    exact ne (S.bd_inj e)
  choose b hb supp _ _ eq using fun i => exists_bump (ev i)
  refine ⟨fun t => ∑ i, (b i t : ℂ) * F i t, fun t => ?_, fun i => ?_⟩
  · apply RegAt.sum
    intro i _
    by_cases ht : t ∈ tsupport (b i)
    · exact (hb i t).ofReal.mul (supp i ht).1
    · refine (regAt_const (c := 0)).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with z hz
      rw [hz,Pi.zero_apply,Complex.ofReal_zero,zero_mul]
  · have ev' : ∀ᶠ t in 𝓝 (bd' i), ∀ j, j ≠ i → b j t = 0 := by
      refine eventually_all.mpr fun j => ?_
      by_cases hn : j ≠ i
      · have nh : bd' i ∉ tsupport (b j) := fun hm =>
          (supp j hm).2 ⟨i,Ne.symm hn,rfl⟩
        exact (notMem_tsupport_iff_eventuallyEq.mp nh).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ en => (hn en).elim
    filter_upwards [ev',eq i] with t he he'
    rw [Fintype.sum_eq_single i, he',Pi.one_apply,Complex.ofReal_one,one_mul]
    intro j hj
    rw [he j hj,Complex.ofReal_zero,zero_mul]

private lemma primitive (f : Forms M) :
    ∃ G : Xc → ℂ, (∀ t, SmoothAt G t) ∧
      ∀ i, G (bd' i) = 0 ∧
      ∀ (H : Xc → ℂ) (hH : SmoothOn H (⊤ : Opens Xc)), H =ᶠ[𝓝 (bd' i)] G →
        ∀ᶠ t in 𝓝 (bd' i), (S.df f).EqAt (d (ofFun H hH)) t := by
  have loc (i : Dc) :
      ∃ (U : Opens Xc) (_ : bd' i ∈ U) (F : Xc → ℂ) (hF : HolOn F U),
        F (bd' i) = 0 ∧
        ∀ y ∈ U, (S.df f).EqAt (d (ofFun F hF.smoothOn)) y := by
    obtain ⟨γ,rfl⟩ := S.surjective_cusp i
    obtain ⟨U,hU,F,hF,he,h⟩ := S.df_local f γ (Metric.mem_ball_self one_pos)
    refine ⟨U,by rwa [bd_cusp],F,hF,?_,h⟩
    rw [bd_cusp]
    exact he.self_of_nhds.trans (S.cuspPrim_zero ..)
  choose U hU F hF zero germ using loc
  obtain ⟨G,hG,ext⟩ := interpolate S F fun i => (hF i (hU i)).smoothAt
  refine ⟨G,hG,fun i => ⟨(ext i).self_of_nhds.trans (zero i),fun H hH e => ?_⟩⟩
  have eu := (U i).isOpen.eventually_mem (hU i)
  filter_upwards [eu, eventually_eventually_nhds.mpr (eu.and (e.trans (ext i)))] with t ht he
  refine (germ i _ ht).trans (eqAt_d (he.mono fun y hy => ?_) ht trivial)
  rw [(hasDeg_ofFun _).eqAt_iff (hasDeg_ofFun _), value_ofFun hy.1, value_ofFun, hy.2]
  trivial

local notation "P" => ℂ × ℝ

private lemma kernels :
    ∃ (K : ℕ → (P) → ℂ) (C : ℝ),
      (∀ n, ContDiff ℝ ∞ (K n)) ∧ (∀ n x, ‖fderiv ℝ (K n) x‖ ≤ C) ∧
      (∀ n, K n =ᶠ[𝓝 0] Prod.fst) ∧
      (∀ x ≠ 0, ∀ᶠ n in atTop, K n =ᶠ[𝓝 x] 0) := by
  let b : ContDiffBump (0 : P) := ⟨1,2,by norm_num,by norm_num⟩
  let B (t : P) := b t • t.1
  have hd : ContDiff ℝ ∞ B := b.contDiff.smul contDiff_fst
  have hc : HasCompactSupport B := b.hasCompactSupport.smul_right
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  let k (n : ℕ) := (n : ℝ) + 1
  have kp (n) : 0 < k n := by unfold k; positivity
  refine ⟨fun n => (k n)⁻¹ • (fun t => B (k n • t)), C, ?_, ?_, ?_, ?_⟩
  · intro n
    change ContDiff ℝ ∞ (fun t => (k n)⁻¹ • B (k n • t))
    fun_prop
  · intro n x
    rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,
      inv_smul_smul₀ (kp n).ne']
    apply hC
  · intro n
    have ct : Tendsto (fun t : P => k n • t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := k n)).smul (tendsto_id (x := 𝓝 (0 : P)))
    filter_upwards [ct.eventually b.eventuallyEq_one] with t ht
    simp only [Pi.smul_apply,B]
    rw [ht,Pi.one_apply,one_smul,Prod.smul_fst,inv_smul_smul₀ (kp n).ne']
  · intro x hx
    have hk : Tendsto k atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [(hk.atTop_mul_const (norm_pos_iff.mpr hx)).eventually
      (eventually_gt_atTop b.rOut)] with n hn
    have ct : ContinuousAt (fun y => k n * ‖y‖) x := by fun_prop
    filter_upwards [ct.eventually (lt_mem_nhds hn)] with y hy
    have hm : b.rOut ≤ dist (k n • y) 0 := by
      rw [dist_zero_right,norm_smul, Real.norm_of_nonneg (kp n).le]
      exact hy.le
    simp only [Pi.smul_apply,B]
    rw [b.zero_of_le_dist hm,zero_smul,smul_zero,Pi.zero_apply]

private lemma bound_cutoff (f : Forms M)
    (p : Xc → P) (hp : ∀ t, SmoothAt p t)
    (L : ℕ → (P) → ℂ) (hL : ∀ n, ContDiff ℝ ∞ (L n)) {C}
    (bound : ∀ n t, ‖fderiv ℝ (L n) t‖ ≤ C)
    (hG : ∀ n, SmoothOn (L n ∘ p) (⊤ : Opens Xc))
    (γ : SL(2, ℤ)) (K : Set ℂ) (hK : IsCompact K) (h : K ⊆ Metric.ball 0 1) :
    ∃ B : ℝ, ∀ n, ∀ t ∈ K,
      ‖(S.df f - d (ofFun _ (hG n))).eval (S.disk γ) t‖ ≤ B := by
  let r := p ∘ S.disk γ
  have tests {t} (ht : t ∈ K) : Tests ⊤ (S.disk γ) t :=
    ⟨(S.diskIso γ (h ht)).holAt.smoothAt,trivial⟩
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (fun _ ht => ((S.df f).smoothAt_eval (tests ht)).continuousAt.continuousWithinAt)
  have hr {t} (ht : t ∈ K) : ContDiffAt ℝ ∞ r t :=
    ((hp _).comp (tests ht).smoothAt).contDiffAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (fun _ ht => ((hr ht).continuousAt_fderiv (by simp)).continuousWithinAt)
  let l := (Ext.ι (E := ℂ)).toContinuousLinearMap
  refine ⟨D + ‖l‖ * (C * A), fun n t ht => ?_⟩
  rw [eval_sub,eval_d_ofFun (tests ht),
    show (L n ∘ p) ∘ S.disk γ = L n ∘ r from rfl,
    fderiv_comp _ ((hL n).differentiable (by simp) _) ((hr ht).differentiableAt (by simp))]
  refine (norm_sub_le ..).trans (add_le_add (hD t ht) ((l.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul (bound n _)
    (hA t ht) (norm_nonneg _) ((norm_nonneg _).trans (bound 0 0)))

theorem exists_cutoff (f : Forms M) : Nonempty (S.Cutoff f) := by
  obtain ⟨F,hF,h⟩ := primitive S f
  obtain ⟨a,ha,detect⟩ := detect_boundary S
  obtain ⟨L,C,hL,bound,near,far⟩ := kernels
  let p (x : Xc) := (F x, a x)
  have hp (x) : SmoothAt p x := (hF _).prodMk (ha _)
  have hG (n) : SmoothOn (L n ∘ p) (⊤ : Opens Xc) :=
    fun _ _ => (smoothAt_of_contDiff (hL _)).comp (hp _)
  have g (i n) : L n ∘ p =ᶠ[𝓝 (bd' i)] F := by
    have e : p (bd' i) = 0 := Prod.ext (h i).1 ((detect _).mpr ⟨i,rfl⟩)
    exact ((hp _).continuousAt.tendsto).eventually (e.symm ▸ near n)
  refine ⟨{
    form n := S.df f - d (ofFun _ (hG n))
    rep n := ?_
    away n := ⟨fun i => ?_⟩
    deg n := (S.df_deg _).sub (hasDeg_ofFun _).d
    agree y := ?_
    bound := bound_cutoff S f p hp L hL bound hG
  }⟩
  · rw [sub_eq_add_neg, ← map_neg]
    apply (S.rep_df _).add_exact
    rw [map_neg,neg_eq_zero]
    refine ((hasDeg_ofFun _).pull ..).ext (hasDeg_zero _) fun i hi => ?_
    erw [value_zero, value_pull _ hi, value_ofFun]
    · exact (g i n).self_of_nhds.trans (h i).1
    · trivial
  · filter_upwards [(h i).2 _ (hG n) (g i n)] with t ht
    simpa [ZeroAt] using ht.sub (.refl (d (ofFun _ (hG n))) _)
  · let x := S.inc.pt y
    have e : p x ≠ 0 := by
      intro he
      have hm := (detect x).mp (congrArg Prod.snd he)
      rw [range_bd] at hm
      exact hm ⟨y,rfl⟩
    filter_upwards [far _ e] with n hn
    have hd : (d (ofFun _ (hG n))).EqAt (0 : Form Xc) x := by
      rw [← show d 0 = (0 : Form Xc) from map_zero _]
      refine eqAt_d ?_ trivial trivial
      filter_upwards [(hp x).continuousAt.eventually hn] with t ht
      rw [(hasDeg_ofFun _).eqAt_iff (hasDeg_zero _),value_zero,value_ofFun]
      · exact ht
      · trivial
    simpa using (EqAt.refl (S.df f) x).sub hd

end Cutoff
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
