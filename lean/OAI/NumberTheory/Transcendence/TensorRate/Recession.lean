module

public import OAI.NumberTheory.Transcendence.TensorRate.LowerDilation
public import OAI.NumberTheory.Transcendence.TensorRate.Convexity

/-!
# Dilation

Compare `OAI.NumberTheory.Transcendence.Schanuel.Cube.Plane` (esp. affine combinations,
zoom) and, for tangent prices, OAI SpectralBooks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical
open Filter Topology

variable {K E F S : Type} [Field K] [Field F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Price K E}

namespace Expand

lemma convex [PriceHull] (hd : p.d = dist) (x : Obj K S) (f g : S → E)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    p (Obj.map (fun i => (1-t) • f i + t • g i) x) ≤
      (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  refine PriceHull.joint _ _ _ _ _ _ ht (fun i => ?_) (fun i => ?_)
  · rw [hd, ← AffineMap.lineMap_apply_module,
      dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [hd, ← AffineMap.lineMap_apply_module,
      dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

lemma tip [PriceHull] (hd : p.d = dist) (x : Obj K S) (f : S → E) (v : E)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    p (Obj.map (fun i => (1-t) • f i + t • v) x) ≤ (1-t) * p (Obj.map f x) := by
  simpa only [p.colocate,mul_zero,add_zero] using convex hd x f (fun _ => v) ht

lemma add_le [PriceHull] (hd : p.d = dist) (x : Obj K S) (f : S → E) (v : E) :
    p (Obj.map (fun i => f i + v) x) ≤ p (Obj.map f x) := by
  apply le_of_tendsto (Crossing.tendsto_place p x (l := 𝓝[>] (0:ℝ))
    (fun t i => (1-t) • f i + v) _ (fun i => ?_))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    have h := tip hd x f (t⁻¹ • v) ⟨ht.1.le,ht.2.le⟩
    simp_rw [smul_inv_smul₀ ht.1.ne'] at h
    exact h.trans (mul_le_of_le_one_left (p.nonneg _) (sub_le_self _ ht.1.le))
  · rw [hd,← tendsto_iff_dist_tendsto_zero]
    have h : Continuous (fun t : ℝ => (1-t) • f i + v) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

lemma add [PriceHull] (hd : p.d = dist) (v : E) (x : Obj K E) :
    p (Obj.map (· + v) x) = p x :=
  le_antisymm (by simpa [Obj.map_id] using add_le hd x id v)
    (by simpa only [add_neg_cancel_right,show (fun i : E => i) = id from rfl, Obj.map_id] using
       add_le hd x (· + v) (-v))

def ratio (p : Price K E) (r : ℝ) (x : Obj K E) : ℝ :=
  p (Obj.map (r • ·) x) / r

lemma zoom (hd : p.d = dist) {r : ℝ} (hr : 0 < r) :
    ∃ q : Price K E, (q : Obj K E → ℝ) = ratio p r ∧ q.d = dist := by
  refine ⟨(p.pull (r • ·)).scale r⁻¹ (by positivity), funext fun x => ?_, ?_⟩
  · rw [Price.scale_apply,Price.pull_apply,inv_mul_eq_div,ratio]
  funext a b
  rw [Price.d_scale, Price.d_pull, hd, dist_smul₀, Real.norm_of_nonneg hr.le,
    inv_mul_cancel_left₀ hr.ne']

lemma mono [PriceHull] (hd : p.d = dist) (x : Obj K E) :
    MonotoneOn (fun r => ratio p r x) (Set.Ioi 0) := by
  intro r (hr : 0 < r) s (hs : 0 < s) h
  have g := tip hd x (s • ·) 0 (t := 1 - r/s)
    ⟨sub_nonneg.mpr ((div_le_one hs).mpr h),sub_le_self _ (by positivity)⟩
  simp only [smul_zero, add_zero, sub_sub_cancel, smul_smul, div_mul_cancel₀ _ hs.ne'] at g
  unfold ratio
  rw [div_le_iff₀ hr]
  exact g.trans_eq (by ring)

lemma one (p : Price K E) (x : Obj K E) : ratio p 1 x = p x := by
  rw [ratio,show ((1:ℝ) • ·) = id from funext (one_smul ℝ), Obj.map_id, div_one]

lemma system (hd : p.d = dist) {l : Filter ℝ} [l.NeBot] (pos : ∀ᶠ r in l, 0 < r)
    (hom : ∀ t : ℝ, 0 < t → Tendsto (t * ·) l l)
    (lim : ∀ x, ∃ z, Tendsto (fun r => ratio p r x) l (𝓝 z)) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      ∀ x, Tendsto (fun r => ratio p r x) l (𝓝 (q x)) := by
  choose q h using lim
  have : IsPrice q := by
    refine Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr h) ?_
    filter_upwards [pos] with r hr
    obtain ⟨w,e,_⟩ := zoom hd hr
    rw [← e]
    exact w.spec
  refine ⟨⟨q,this⟩,?_,?_,h⟩
  · funext a b
    refine tendsto_nhds_unique (h _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [pos] with r hr
    obtain ⟨w,e,d⟩ := zoom hd hr
    rw [← e,← d]
    rfl
  intro t ht x
  refine tendsto_nhds_unique (h _) ((((h x).comp (hom t ht)).const_mul t).congr ?_)
  intro r
  simp only [Function.comp_apply,ratio,Obj.map_map,Function.comp_def,smul_smul,
    mul_comm r t,mul_div_assoc',mul_div_mul_left _ _ ht.ne']

lemma gloss (σ : F →+* K) (hc : ConeRates (p : Obj K E → ℝ)) :
    ConeRates (back σ p : Obj F E → ℝ) := by
  intro t ht x
  rw [back_obj,← Obj.map_base,hc t ht]; rfl

end Expand

open Expand

theorem Recession.of_prerequisites [PriceHull] : Recession where
  translate _ := add
  ratio _ := mono
  up {K E} _ _ _ p hd := by
    have lim (x) : ∃ z, Tendsto (fun r => Expand.ratio p r x) atTop (𝓝 z) := by
      have h : Monotone (fun r => Expand.ratio p (max r 1) x) :=
        fun _ _ k => mono hd x (Set.mem_Ioi.mpr (by positivity))
          (Set.mem_Ioi.mpr (by positivity)) (by gcongr)
      refine ⟨_,(tendsto_atTop_ciSup h ?_).congr' ?_⟩
      · obtain ⟨M,s,k⟩ := Price.bound dist x
        refine ⟨M,?_⟩
        rintro _ ⟨r,rfl⟩
        obtain ⟨w,e,d⟩ := zoom hd (r := max r 1) (by positivity)
        dsimp only
        rw [← e]; exact k w (by rw [d]; exact fun _ _ _ _ => le_rfl)
      · filter_upwards [eventually_ge_atTop 1] with r hr using by rw [max_eq_left hr]
    obtain ⟨q,d,c,h⟩ := system hd (eventually_gt_atTop 0)
      (fun t ht => tendsto_id.const_mul_atTop ht) lim
    refine ⟨q,d,c,fun x => ge_of_tendsto (h x) ?_,h⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    simpa only [one] using mono hd x (Set.mem_Ioi.mpr zero_lt_one) (zero_lt_one.trans_le hr) hr
  down p hd := by
    obtain ⟨q,d,c,h⟩ := system hd (l := 𝓝[>] 0) self_mem_nhdsWithin
      (fun t ht => tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge)
      (fun x => ⟨_,(mono hd x).tendsto_nhdsGT ⟨0,by
        rintro _ ⟨r,hr,rfl⟩
        exact div_nonneg (p.nonneg _) (le_of_lt hr)⟩⟩)
    refine ⟨q,d,c,fun x => le_of_tendsto (h x) ?_,h⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    simpa only [one] using mono hd x hr.1 (Set.mem_Ioi.mpr zero_lt_one) hr.2.le

theorem FlatDilation.of_prerequisites [Recession] [ModularLaws] : FlatDilation := by
  intro K E _ _ _ p hd
  obtain ⟨_,_,σ,q,rfl,m⟩ := serve p
  rw [back_d] at hd
  refine ⟨fun v x => ?_,fun x => ?_,?_⟩
  · rw [back_obj,← Obj.map_base,Recession.translate q hd]; rfl
  · simp only [back_obj,← Obj.map_base]
    exact Recession.ratio q hd _
  obtain ⟨w,d,c,k,h⟩ := Recession.up q hd
  have l (x) :
      Tendsto (fun r : ℝ => back σ q (Obj.map (r • ·) x) / r)
        atTop (𝓝 (back σ w x)) := by
    simp only [back_obj,← Obj.map_base]
    exact h _
  refine ⟨back σ w,(back_d ..).trans d,gloss _ c,fun _ => k _,l,?_,?_,m _⟩
  · intro x r hr
    simp only [back_obj,← Obj.map_base]
    apply (div_le_iff₀' hr).mpr
    rw [← c r hr]
    exact k _
  · intro I x y hy f
    apply le_of_tendsto_of_tendsto (l _) (l _)
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [Obj.map_map,Obj.map_map]
    exact div_le_div_of_nonneg_right (hy _) hr

theorem LowerDilation.of_prerequisites [Recession] [ModularLaws] : LowerDilation := by
  intro K E _ _ _ p hd
  obtain ⟨_,_,σ,q,rfl,m⟩ := serve p
  rw [back_d] at hd
  obtain ⟨w,d,c,k,h⟩ := Recession.down q hd
  refine ⟨back σ w,(back_d ..).trans d,gloss _ c,fun _ => k _,fun x => ?_,m _⟩
  simp only [back_obj,← Obj.map_base]
  exact h _

end OAI.NumberTheory.Transcendence.TensorRate
