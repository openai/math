module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Grid
import OAI.NumberTheory.Langlands.Tensor.TopologyCompact
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# The axis price is independent of the parallel slice chosen

Translate along a line perpendicular to the axis. The price of any one
nonzero test is convex, and bounded above by compactness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Filter Price
open scoped Topology

variable {X Y K : Type} [Field K] {τ : Tariff K}

public theorem deficit_map (p q : Price Y K) (τ : Tariff K) (f : X → Y) (x) :
    deficit p q τ (x.map f) = deficit (p.along f) (q.along f) τ x := by
  rw [deficit,value_map,value_map,fee_map]; rfl

public theorem Local.along {p q : Price Y K} (hq : Local p τ q) (f : X → Y) :
    Local (p.along f) τ (q.along f) :=
  ⟨hq.law.along _,fun x => deficit_map p q τ f x ▸ hq.dominated (x.map f)⟩

public theorem homogeneous_along [SMul ℝ X] [SMul ℝ Y] {p : Price Y K}
    (hp : p.Homogeneous) {f : X → Y}
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t • f x) :
    (p.along f).Homogeneous := by
  intro t ht
  rw [←scale_along,←hp t ht,along_along,along_along]
  exact congrArg p.along (funext (hh t ht))

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

public theorem metric_along {p : Price Y K}
    (hp : p.MetricLaw τ) {f : X → Y}
    (hd : ∀ x y, dist (f x) (f y) = dist x y) :
    (p.along f).MetricLaw τ :=
  ⟨hp.toLaw.along _,fun x y => by rw [along_gap,hp.gap_eq,hd]⟩

public theorem Successful.along [SMul ℝ X] [SMul ℝ Y]
    {p : Price Y K} {P : Round K → Prop}
    (hp : Successful P p) (f : X → Y) (hd : ∀ x y, dist (f x) (f y) = dist x y)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t • f x) :
    Successful P (p.along f) := by
  refine ⟨metric_along hp.metric hd,homogeneous_along hp.homogeneous hh,
    fun R hR x => ?_⟩
  obtain ⟨q,hq,h⟩ := hp.budget R hR (x.map f)
  refine ⟨_,fun i => (hq i).along f,?_⟩
  simpa only [deficit_map,R.cost_map] using h

private theorem midpoint_constant {g : ℝ → ℝ}
    (hb : BddAbove (Set.range g))
    (h : ∀ s t, g s ≤ 2⁻¹ * g t + 2⁻¹ * g (2*s-t)) (s t : ℝ) :
    g s = g t := by
  have e t : g t = ⨆ u, g u := by
    refine le_antisymm (le_ciSup hb t) ?_
    have k : ⨆ u, g u ≤ 2⁻¹ * g t + 2⁻¹ * ⨆ u, g u :=
      ciSup_le fun u => (h u t).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_ciSup hb _) (by norm_num)))
    linarith
  exact (e s).trans (e t).symm

private theorem parallel [PlacementAPI] {p : Price Y K} (hp : p.MetricLaw .trivial)
    (f : ℝ → X → Y) (hd : ∀ t x y, dist (f t x) (f t y) = dist x y)
    (hmid : ∀ t s x, dist (f t x) (f s x) = 2⁻¹ * dist (f t x) (f (2*s-t) x)) :
    p.along (f 1) = p.along (f 0) := by
  let q t := p.along (f t)
  have hl t : (q t).Law .trivial := hp.toLaw.along _
  funext z
  by_cases hz : z = 0
  · exact ((hl _).bot.mpr hz).trans ((hl _).bot.mpr hz).symm
  let x : Ticket X K := ⟨z,hz⟩
  change q 1 x.val = q 0 x.val
  rw [value_cast (hl _),value_cast (hl _),WithBot.coe_eq_coe]
  apply midpoint_constant (g:=fun t => value (q t) x)
  · have c := isCompact_law_gap_le (K:=K) .trivial (dist (α:=X))
    refine (c.bddAbove_image (f:=fun r => value r x) ?_).mono ?_
    · exact continuousOn_iff_continuous_domRestrict.mpr
        (continuous_value continuous_subtype_val (fun r => r.property.1) x)
    · rintro _ ⟨t,rfl⟩
      exact ⟨q t,⟨hl t,fun _ _ => ((metric_along hp (hd t)).gap_eq _ _).le⟩,rfl⟩
  · intro s t
    rw [←WithBot.coe_le_coe,WithBot.coe_add,WithBot.coe_mul,WithBot.coe_mul]
    simp only [←value_cast (hl _),q, along_relabel]
    induction x.val using Test.ind with | _ A u =>
    simp only [Test.relabel_mk]
    refine hp.toLaw.eval_convex rfl A u _ _ _ (by norm_num) (by norm_num)
      (by norm_num) ?_ ?_
    · intro i; rw [hp.gap_eq,hp.gap_eq,hmid]
    · intro i; rw [hp.gap_eq,hp.gap_eq,dist_comm,hmid,
        show 2*s-(2*s-t) = t by ring,dist_comm]

namespace Grid

public scoped instance {I X : Type} [Zero X] : Zero (ArraySpace I X) :=
  ⟨WithLp.toLp 2 (fun _ => 0)⟩

variable {I : Type} [DecidableEq I] [Fintype I]
variable [Zero X] [MulAction ℝ X]
variable {P : Round K → Prop} {p : Price (ArraySpace I X) K}

@[expose] public def axis (p : Price (ArraySpace I X) K) (i : I) : Price X K :=
  p.along (slice i 0)

public theorem axis_success (fr : Frame X) (hp : Successful P p)
    (i : I) : Successful P (axis p i) := by
  refine hp.along _ (slice_dist i 0) ?_
  intro t _ x
  ext j
  change (if j = i then t • x else 0) = t • (if j = i then x else 0)
  split
  · rfl
  · exact (fr.smul_zero _).symm

public theorem along_slice [PlacementAPI] (fr : Frame X) (hp : p.MetricLaw .trivial)
    (i : I) (x : ArraySpace I X) :
    p.along (slice i x) = axis p i := by
  let ray (t : ℝ) := if t = 0 then 0 else t • x
  have hd t s j : dist (ray t j) (ray s j) = |t-s| * dist (x j) 0 := by
    unfold ray
    split
    · subst t; split
      · subst s; simp
      · rw [dist_comm,zero_sub,abs_neg]
        exact fr.center _ _
    · split
      · subst s; rw [sub_zero]; exact fr.center _ _
      · exact fr.ray _ _ _
  suffices p.along (slice i (ray 1)) = p.along (slice i (ray 0)) by
    simpa [ray,axis] using this
  refine parallel hp (fun t => slice i (ray t)) (fun _ => slice_dist _ _) ?_
  intro t s u
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq,mul_pow,dist_sq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [slice,WithLp.ofLp_toLp]
  split
  · simp
  · rw [hd,hd,show t-(2*s-t) = 2*(t-s) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring

end Grid

end OAI.NumberTheory.Langlands.Tensor.Branching
