module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryPaths
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Primitive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Length and distance

Every path class can be represented with Lipschitz development: piecewise, even
with each piece a radial path in a power-map chart. Thus the infimal length
is well defined. We obtain a compatible intrinsic metric and show Lipschitz
of development is equivalent to Lipschitz of the path.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface
namespace GeometryProof

open Topology Set
open Filter hiding mk
open Curves (πpath)
open Path.Homotopic.Quotient
open scoped unitInterval


variable {B : Profile}

section shrink

variable (B) (x : B.X) {a b : ℝ}

lemma continuous_shrink : Continuous (B.shrink x) := by
  have := B.k_pos x
  exact continuous_id.rpow_const (fun _ => .inr (by positivity))

lemma shrink_zero : B.shrink x 0 = 0 := Real.zero_rpow (by have := B.k_pos x; positivity)
lemma shrink_one : B.shrink x 1 = 1 := Real.one_rpow _
lemma shrink_nonneg (ha : 0 ≤ a) : 0 ≤ B.shrink x a := Real.rpow_nonneg ha _
lemma shrink_pos (ha : 0 < a) : 0 < B.shrink x a := Real.rpow_pos_of_pos ha _

lemma shrink_mul (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.shrink x (a*b) = B.shrink x a * B.shrink x b := Real.mul_rpow ha hb

lemma shrink_pow (ha : 0 ≤ a) : B.shrink x a ^ B.k x = a := by
  rw [Profile.shrink, one_div]
  exact Real.rpow_inv_natCast_pow ha (B.k_pos x).ne'

lemma shrink_smul_pow (ha : 0 ≤ a) (z : ℂ) :
    (B.shrink x a • z) ^ B.k x = a • z ^ B.k x := by
  rw [Complex.real_smul, mul_pow, ← Complex.ofReal_pow, shrink_pow B x ha]
  rfl

lemma shrink_le_one (t : I) : B.shrink x t ≤ 1 :=
  Real.rpow_le_one t.prop.1 t.prop.2 (by positivity)

end shrink

variable (α : Raw B) {x y z : B.X}

include α in
lemma disks : Disks B.X := by
  intro x
  obtain ⟨e,h,-,r,hr,ht⟩ := α.centered_disk x univ_mem
  exact ⟨_, h.nhds, source_simply e hr ht⟩

structure Disk (x : B.X) where
  new ::
  e : OpenPartialHomeomorph B.X ℂ
  centered : Centered B α.c x e
  r : ℝ
  pos : 0 < r
  target : e.target = Metric.ball 0 r

lemma disk (x : B.X) {U : Set B.X} (u : U ∈ 𝓝 x) :
    ∃ D : Disk α x, D.e.source ⊆ U := by
  obtain ⟨e,h,sub,r,hr,ht⟩ := α.centered_disk x u
  exact ⟨⟨_, h, r, hr, ht⟩, sub⟩

namespace Disk

variable {α} (D : Disk α x)

lemma bound (hy : y ∈ D.e.source) : ‖D.e y‖ < D.r := by
  simpa [D.target] using D.e.map_source hy

lemma simply : IsSimplyConnected D.e.source := source_simply D.e D.pos D.target

lemma ev {p : Path x y} (hp : range p ⊆ D.e.source) :
    α.c.ev (mk p) = D.e y ^ B.k x := by
  simp [D.centered.prim _ hp, D.centered.zero, (B.k_pos x).ne']

lemma path_in_chart (hy : y ∈ D.e.source) (hz : z ∈ D.e.source)
    (f : I → ℂ) (cf : Continuous f) (m : ∀ t, f t ∈ D.e.target)
    (h₀ : f 0 = D.e y) (h₁ : f 1 = D.e z) :
    ∃ p : Path y z, range p ⊆ D.e.source ∧ ∀ t, D.e (p t) = f t := by
  refine ⟨⟨⟨D.e.symm ∘ f, D.e.continuousOn_invFun.comp_continuous cf m⟩, ?_, ?_⟩,
    range_subset_iff.mpr (fun t => D.e.map_target (m t)), fun t => D.e.right_inv (m t)⟩
  · exact (congrArg D.e.symm h₀).trans (D.e.left_inv hy)
  · exact (congrArg D.e.symm h₁).trans (D.e.left_inv hz)

lemma radial (hy : y ∈ D.e.source) :
    ∃ p : Path x y, range p ⊆ D.e.source ∧ α.Straight p ∧
      ∀ t, D.e (p t) = B.shrink x t • D.e y := by
  have m (t : I) : B.shrink x t • D.e y ∈ D.e.target := by
    rw [D.target, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (shrink_nonneg B x t.prop.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shrink_le_one B x t)).trans_lt (D.bound hy)
  obtain ⟨p,hp,e⟩ := D.path_in_chart D.centered.mem hy (fun t => B.shrink x t • D.e y)
    (((continuous_shrink B x).comp continuous_subtype_val).smul continuous_const)
    m (by simp [shrink_zero, D.centered.zero]) (by simp [shrink_one])
  refine ⟨_, hp, fun t => ?_, e⟩
  rw [dev_of_primitive _ _ D.centered.prim hp, D.ev hp]
  rw [e, shrink_smul_pow B x t.prop.1, D.centered.zero, zero_pow (B.k_pos x).ne', sub_zero]

lemma chord (hx : x ∉ B.marks) (hy : y ∈ D.e.source) (hz : z ∈ D.e.source) :
    ∃ p : Path y z, range p ⊆ D.e.source ∧ α.Straight p := by
  have cv : Convex ℝ D.e.target := D.target ▸ convex_ball _ _
  let f := Path.segment (D.e y) (D.e z)
  have m : range f ⊆ D.e.target := by
    rw [show f = _ from rfl, Path.range_segment]
    exact cv.segment_subset (D.e.map_source hy) (D.e.map_source hz)
  obtain ⟨p,hp,e⟩ := D.path_in_chart hy hz f f.continuous
    (range_subset_iff.mp m) f.source f.target
  refine ⟨_, hp, fun t => ?_⟩
  have prim := D.centered.regular hx
  rw [dev_of_primitive _ _ prim hp, prim _ hp, e]
  simp [f, Path.segment_apply, AffineMap.lineMap_apply_module, sub_smul, smul_sub]
  abel

end Disk

section length

def rates (p : πpath x y) : Set ℝ := {a | ∃ q, mk q = p ∧ α.Cost q a}

lemma rates_nonneg {p : πpath x y} {a} (h : a ∈ rates α p) : 0 ≤ a := by
  obtain ⟨q,-,hq⟩ := h
  exact cost_nonneg hq

lemma rates_bdd (p : πpath x y) : BddBelow (rates α p) :=
  ⟨0, fun _ h => rates_nonneg _ h⟩

lemma rates_positive (p : πpath x y) : ∃ a, 0 < a ∧ a ∈ rates α p := by
  let P (x y : B.X) (p : πpath x y) := ∃ a, 0 < a ∧ a ∈ rates α p
  have straight {x y} (p : Path x y) (h : α.Straight p) : P x y (mk p) := by
    refine ⟨‖α.c.ev (mk p)‖+1, by positivity, _, rfl, cost_mono (cost_straight h) ?_⟩
    linarith
  have trans : ∀ x y z p q, P x y p → P y z q → P x z (p.trans q) := by
    rintro x y z _ _ ⟨a,ha,p,rfl,hp⟩ ⟨b,hb,q,rfl,hq⟩
    exact ⟨_, add_pos ha hb, cost_glue ha hb hp hq⟩
  refine Curves.path_induction P trans ?_ x y p
  intro w
  obtain ⟨D,-⟩ := disk α w univ_mem
  refine ⟨_, D.centered.nhds, ?_⟩
  intro x y p hp
  obtain ⟨q,hq,kq,-⟩ := D.radial (hp p.source_mem_range)
  obtain ⟨r,hr,kr,-⟩ := D.radial (hp p.target_mem_range)
  have e : mk p = (mk q.symm).trans (mk r) := by
    rw [← mk_trans]
    exact Curves.path_class_eq D.simply hp (by rwa [Path.trans_range, Path.symm_range,
      union_subset_iff, and_iff_left hr])
  rw [e]; exact trans _ _ _ _ _ (straight _ (straight_symm kq)) (straight _ kr)

lemma rates_nonempty (p : πpath x y) : (rates α p).Nonempty :=
  (rates_positive α p).imp (fun _ h => h.2)

lemma le_length {p : πpath x y} {a}
    (h : ∀ b (q : Path x y), mk q = p → α.Cost q b → a ≤ b) :
    a ≤ α.length p := by
  apply le_csInf (rates_nonempty α p)
  rintro b ⟨q,e,k⟩
  exact h b q e k

lemma length_nonneg (p : πpath x y) : 0 ≤ α.length p :=
  le_length α fun _ _ _ h => cost_nonneg h

lemma cost_of_gt {p : πpath x y} {a} (h : α.length p < a) :
    ∃ q, mk q = p ∧ α.Cost q a := by
  obtain ⟨_, ⟨q,e,k⟩, l⟩ := exists_lt_of_csInf_lt (rates_nonempty α p) h
  exact ⟨q,e,cost_mono k l.le⟩

lemma length_le {α : Raw B} {p : Path x y} {a} (h : α.Cost p a) : α.length (mk p) ≤ a :=
  csInf_le (rates_bdd α (mk p)) ⟨_, rfl, h⟩

lemma length_cast (p : πpath x y) {x' y'} (hx : x' = x) (hy : y' = y) :
    α.length (p.cast hx hy) = α.length p := by subst x' y'; simp

lemma length_refl (x : B.X) : α.length (.refl x) = 0 :=
  (show α.length (mk (.refl x)) ≤ 0 from length_le (cost_refl α x)).antisymm (length_nonneg ..)

lemma length_symm (p : πpath x y) : α.length p.symm = α.length p := by
  have le {x y} (p : πpath x y) : α.length p.symm ≤ α.length p := by
    apply le_length; rintro a q rfl hq
    rw [← mk_symm]
    exact length_le (cost_symm hq)
  exact (le p).antisymm (by simpa using le p.symm)

lemma length_trans (p : πpath x y) (q : πpath y z) :
    α.length (p.trans q) ≤ α.length p + α.length q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a := α.length p + ε / 2
  let b := α.length q + ε / 2
  have ha : α.length p < a := lt_add_of_pos_right _ (half_pos hε)
  have hb : α.length q < b := lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨p,ep,hp⟩ := cost_of_gt α ha
  obtain ⟨q,eq,hq⟩ := cost_of_gt α hb
  obtain ⟨r,er,hr⟩ := cost_glue ((length_nonneg ..).trans_lt ha)
    ((length_nonneg ..).trans_lt hb) hp hq
  rw [ep, eq] at er
  rw [← er]
  exact (length_le hr).trans_eq (by dsimp [a,b]; ring)

lemma norm_ev_le_length (p : πpath x y) : ‖α.c.ev p‖ ≤ α.length p := by
  apply le_length; rintro a p rfl hp; exact cost_ev hp

lemma length_straight' {p : Path x y} (h : α.Straight p) :
    α.length (mk p) = ‖α.c.ev (mk p)‖ :=
  (norm_ev_le_length α _).antisymm' (length_le (cost_straight h))

lemma locally_length (x : B.X) :
    ∃ U ∈ 𝓝 x, ∀ ⦃y⦄ (p : Path x y), range p ⊆ U →
      α.length (mk p) = ‖α.c.ev (mk p)‖ := by
  obtain ⟨D,-⟩ := disk α x univ_mem
  refine ⟨_, D.centered.nhds, ?_⟩
  intro y p hp
  obtain ⟨q,hq,k,-⟩ := D.radial (hp p.target_mem_range)
  rw [Curves.path_class_eq D.simply hp hq]
  exact length_straight' α k

lemma locally_length_reg (hx : x ∉ B.marks) :
    ∃ U ∈ 𝓝 x, ∀ ⦃y z : B.X⦄ (p : Path y z), range p ⊆ U →
      α.length (mk p) = ‖α.c.ev (mk p)‖ := by
  obtain ⟨D,-⟩ := disk α x univ_mem
  refine ⟨_, D.centered.nhds, ?_⟩
  intro y z p hp
  obtain ⟨q,hq,k⟩ := D.chord hx (hp p.source_mem_range) (hp p.target_mem_range)
  rw [Curves.path_class_eq D.simply hp hq]
  exact length_straight' α k

end length

section metric

lemma d_le_length (p : πpath x y) : α.d x y ≤ α.length p :=
  ciInf_le (by exact ⟨0, forall_mem_range.mpr (length_nonneg α)⟩) p

local instance pathNE (x y : B.X) : Nonempty (πpath x y) := ⟨mk (PathConnectedSpace.somePath ..)⟩
lemma d_nonneg (x y : B.X) : 0 ≤ α.d x y := le_ciInf (length_nonneg α)

lemma d_self (x : B.X) : α.d x x = 0 :=
  (d_nonneg ..).antisymm' ((d_le_length ..).trans_eq (length_refl ..))

lemma d_comm (x y : B.X) : α.d x y = α.d y x := by
  have h x y : α.d x y ≤ α.d y x :=
    le_ciInf (fun _ => (d_le_length ..).trans_eq (length_symm ..))
  exact le_antisymm (h ..) (h ..)

lemma d_triangle (x y z : B.X) : α.d x z ≤ α.d x y + α.d y z :=
  le_ciInf_add_ciInf (fun _ _ => (d_le_length ..).trans (length_trans ..))

lemma exists_cost_lt {a} (h : α.d x y < a) :
    ∃ b < a, ∃ p : Path x y, α.Cost p b := by
  obtain ⟨p,hp⟩ := exists_lt_of_ciInf_lt h
  obtain ⟨b,hb,ba⟩ := exists_between hp
  obtain ⟨q,-,hq⟩ := cost_of_gt α hb
  exact ⟨_,ba,_,hq⟩

namespace Disk
variable {α} (D : Disk α x)

lemma trap {p : Path x y} {a} (hp : α.Cost p a) (ha : a < D.r ^ B.k x) :
    range p ⊆ D.e.source := by
  -- The chart formula continues along p. Any time where it holds is
  -- mapped into a slightly smaller compact subdisk.
  let ρ := B.shrink x a
  have hρ : 0 ≤ ρ := shrink_nonneg B x (cost_nonneg hp)
  have pow : ρ ^ B.k x = a := shrink_pow B x (cost_nonneg hp)
  have lt : ρ < D.r := lt_of_pow_lt_pow_left₀ _ D.pos.le (pow.trans_lt ha)
  let K := D.e.symm '' Metric.closedBall 0 ρ
  have sub : Metric.closedBall 0 ρ ⊆ D.e.target := by
    rw [D.target]; exact Metric.closedBall_subset_ball lt
  have sub' : K ⊆ D.e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact D.e.map_target (sub hz)
  have cl : IsClosed K :=
    ((isCompact_closedBall ..).image_of_continuousOn (D.e.continuousOn_invFun.mono sub)).isClosed
  let P (t) := p t ∈ D.e.source ∧ α.dev p t = D.e (p t) ^ B.k x
  have small {t} (h : P t) : p t ∈ K := by
    refine ⟨_, ?_, D.e.left_inv h.1⟩
    have e := hp 0 t
    rw [dev_zero, h.2, dist_zero_left, norm_pow] at e
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_pow_le_pow_left₀ (B.k_pos x).ne' hρ
    rw [pow]; exact e.trans (mul_le_of_le_one_right (cost_nonneg hp)
      (by simpa [dist_eq unitInterval.nonneg'] using t.prop.2))
  have lc : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    by_cases ht : p t ∈ D.e.source
    · filter_upwards [small_sub' p t (D.e.open_source.mem_nhds ht)] with u hu
      have uin : p u ∈ D.e.source := hu (p.subpath t u).target_mem_range
      have k := D.centered.prim _ hu
      rw [ev_subpath] at k
      simp only [P, ht, uin, true_and]
      exact propext ⟨fun h => by rwa [h, sub_right_inj] at k,
        fun h => by rwa [h, sub_left_inj] at k⟩
    · have nt : p t ∉ K := mt (@sub' _) ht
      filter_upwards [(p.continuous.tendsto t) (cl.isOpen_compl.mem_nhds nt)] with u nu
      exact propext (iff_of_false (mt small nu) (mt small nt))
  have z : P 0 := by simp [P, D.centered.mem, dev_zero, D.centered.zero, (B.k_pos x).ne']
  exact range_subset_iff.mpr fun t => ((lc.apply_eq_of_preconnectedSpace 0 t).mp z).1

lemma mem (h : α.d x y < D.r ^ B.k x) : y ∈ D.e.source := by
  obtain ⟨_,b,p,k⟩ := exists_cost_lt α h
  exact D.trap k b p.target_mem_range

lemma d (hy : y ∈ D.e.source) : α.d x y = ‖D.e y‖ ^ B.k x := by
  apply le_antisymm
  · obtain ⟨p,hp,k,-⟩ := D.radial hy
    exact (d_le_length α (mk p)).trans_eq (by rw [length_straight' α k, D.ev hp, norm_pow])
  · by_contra! h
    obtain ⟨a,b,p,k⟩ := exists_cost_lt α h
    have r := pow_le_pow_left₀ (norm_nonneg _) (D.bound hy).le (B.k x)
    have e := cost_ev k
    rw [D.ev (D.trap k (b.trans_le r)), norm_pow] at e
    exact b.not_ge e

include D in
lemma tendsto : Tendsto (α.d x) (𝓝 x) (𝓝 0) := by
  have h := (D.e.continuousAt D.centered.mem).tendsto.norm.pow (B.k x)
  rw [D.centered.zero, norm_zero, zero_pow (B.k_pos x).ne'] at h
  exact h.congr' (eventuallyEq_of_mem D.centered.nhds (fun _ hy => (D.d hy).symm))

end Disk

lemma nhds_d (x : B.X) :
    (𝓝 x).HasBasis (0 < ·) fun r => {y | α.d x y < r} := by
  refine ⟨fun U => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨D,hD⟩ := disk α x h
    exact ⟨_, pow_pos D.pos _, fun _ hy => hD (D.mem hy)⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨D,-⟩ := disk α x univ_mem
    exact mem_of_superset (D.tendsto (gt_mem_nhds hr)) h

lemma d_eq_zero : α.d x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨r,hr,s⟩ := (nhds_d α x).mem_iff.mp (compl_singleton_mem_nhds hn)
    exact s (show α.d x y < r from h.trans_lt hr) rfl
  · rintro rfl; exact d_self α x

lemma cost_iff (p : Path x y) (a : ℝ) :
    α.Cost p a ↔ ∀ t u, α.d (p t) (p u) ≤ a * dist t u := by
  constructor
  · exact fun h t u => (d_le_length ..).trans (length_le (cost_subpath h t u))
  · intro h
    apply patch
    intro t
    obtain ⟨D,-⟩ := disk α (p t) univ_mem
    filter_upwards [small_sub' p t D.centered.nhds] with u hu
    have eq : dist (α.dev p t) (α.dev p u) = α.d (p t) (p u) := by
      rw [dist_comm, dist_eq_norm, ← ev_subpath, D.ev hu, norm_pow,
        D.d (hu (p.subpath t u).target_mem_range)]
    exact eq.trans_le (h t u)

end metric

lemma lengthGeometry : LengthGeometry where
  length_nonneg := length_nonneg
  length_cast := length_cast
  length_refl := length_refl
  length_symm := length_symm
  length_trans := length_trans
  norm_ev_le_length := norm_ev_le_length
  d_le_length := d_le_length
  length_le := length_le
  length_subpath_le h t u := length_le (cost_subpath h t u)
  d_nonneg := d_nonneg
  d_self := d_self
  d_comm := d_comm
  d_triangle := d_triangle
  d_eq_zero := d_eq_zero
  nhds_d := nhds_d
  locally_length := locally_length
  locally_length_reg := locally_length_reg
  cost_iff := cost_iff

/-! ### Compactness and attainment -/

attribute [local instance] lengthGeometry

def pathSet (a : ℝ) : Set C(I, B.X) :=
  {f | ∀ t u, α.d (f t) (f u) ≤ a * dist t u}

lemma compact_pathSet (a : ℝ) : IsCompact (pathSet α a) := by
  let := α.metricSpace
  have lip {f : I → B.X} (h : ∀ t u, dist (f t) (f u) ≤ a * dist t u) :
      LipschitzWith a.toNNReal f :=
    .of_dist_le_mul fun t u => (h t u).trans
      (mul_le_mul_of_nonneg_right (show a ≤ (a.toNNReal : ℝ) from le_max_left _ _) dist_nonneg)
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have e : ContinuousMap.toFun '' pathSet α a =
        {f | ∀ t u, dist (f t) (f u) ≤ a * dist t u} := by
      ext f
      constructor
      · rintro ⟨_, h, rfl⟩; exact h
      · exact fun h => ⟨⟨f,(lip h).continuous⟩, h, rfl⟩
    rw [e]
    simp_rw [ofPred_forall]
    exact (isClosed_iInter fun t => isClosed_iInter fun u => isClosed_le
      ((continuous_apply _).dist (continuous_apply _)) continuous_const).isCompact
  · exact (LipschitzWith.uniformEquicontinuous _ _ (fun f => lip f.prop)).equicontinuous

private lemma pathClosedEmbedding (x y : B.X) :
    IsClosedEmbedding (fun p : Path x y => p.toContinuousMap) := by
  have e : range (fun p : Path x y => p.toContinuousMap) =
      {f | f 0 = x ∧ f 1 = y} := by
    ext f
    constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.source,p.target⟩
    · exact fun h => ⟨⟨f,h.1,h.2⟩,rfl⟩
  refine ⟨⟨⟨rfl⟩, ?_⟩, ?_⟩
  · intro p q he
    ext
    exact DFunLike.congr_fun he _
  · rw [e, ofPred_and]
    exact (isClosed_eq (continuous_id.eval continuous_const) continuous_const).inter
      (isClosed_eq (continuous_id.eval continuous_const) continuous_const)

lemma compact_cost (x y : B.X) (a : ℝ) :
    IsCompact {p : Path x y | α.Cost p a} := by
  simp_rw [cost_iff]
  exact (pathClosedEmbedding x y).isCompact_preimage (compact_pathSet ..)

private lemma attain {S : Set (Path x y)} (hS : IsClosed S) (a : ℝ)
    (h : ∀ b > a, ∃ p ∈ S, α.Cost p b) : ∃ p ∈ S, α.Cost p a := by
  let K (b : Ioi a) := {p : Path x y | α.Cost p b} ∩ S
  have compact b : IsCompact (K b) := (compact_cost ..).inter_right hS
  have ne b : (K b).Nonempty := by
    obtain ⟨p,m,c⟩ := h _ b.prop
    exact ⟨p,c,m⟩
  have mono : Monotone K := by
    intro b c le p hp
    exact ⟨cost_mono hp.1 le,hp.2⟩
  have := (pathClosedEmbedding x y).isEmbedding.t2Space
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K mono.directed_ge ne compact (fun b => (compact b).isClosed)
  rw [mem_iInter] at hp
  refine ⟨p, (hp (Classical.ofNonempty)).2, fun t u => ?_⟩
  exact ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi a) continuousAt_id).mul_const _) (by
      filter_upwards [self_mem_nhdsWithin] with b hb using (hp ⟨_,hb⟩).1 t u)

lemma exists_length (p : πpath x y) :
    ∃ q, mk q = p ∧ α.Cost q (α.length p) :=
  attain α ((disks α).localPath.isClosed_fiber p) _ (fun _ h => cost_of_gt α h)

lemma exists_d (x y : B.X) : ∃ p : πpath x y, α.length p = α.d x y := by
  obtain ⟨p,-,k⟩ := attain α (x := x) (y := y) isClosed_univ (α.d x y) (by
    intro _ h
    obtain ⟨_,lt,_,k⟩ := exists_cost_lt α h
    exact ⟨_, trivial, cost_mono k lt.le⟩)
  exact ⟨_, (length_le k).antisymm (d_le_length ..)⟩

lemma length_eq_zero (p : πpath x x) : α.length p = 0 ↔ p = .refl x := by
  constructor
  · intro h
    obtain ⟨q,rfl,k⟩ := exists_length α p
    rw [cost_iff, h] at k
    have e : q = .refl x := by
      ext t
      have m := k t 0
      rw [q.source, zero_mul] at m
      exact (d_eq_zero α).mp (m.antisymm (d_nonneg ..))
    simp [e]
  · rintro rfl; exact length_refl ..

lemma finite_length_le (x y : B.X) (a : ℝ) :
    {p : πpath x y | α.length p ≤ a}.Finite := by
  let : TopologicalSpace (πpath x y) := ⊥
  have : DiscreteTopology (πpath x y) := ⟨rfl⟩
  apply (finite_coe_iff.mp ((compact_cost α x y a).image (disks α).localPath.continuous).finite_of_discrete).subset
  intro p hp
  obtain ⟨q,rfl,k⟩ := exists_length α p
  exact ⟨q, cost_mono k hp, rfl⟩

/-! ### Straightness on regular parts -/

private lemma tight {a b c A B C : ℝ} (tri : c ≤ a + b) (h₁ : a ≤ A) (h₂ : b ≤ B)
    (h₃ : C ≤ c) (h₄ : A + B = C) : a = A ∧ b = B := by constructor <;> linarith

section euclidean

variable {f : I → ℂ} {a : ℝ}
variable (lip : ∀ t u, dist (f t) (f u) ≤ a * dist t u)
include lip

private lemma tight_segment {s t u : I} (st : s ≤ t) (tu : t ≤ u)
    (h : dist (f s) (f u) = a * dist s u) :
    dist (f s) (f t) = a * dist s t ∧ dist (f t) (f u) = a * dist t u ∧
    Wbtw ℝ (f s) (f t) (f u) := by
  have eq : a * dist s t + a * dist t u = a * dist s u := by rw [← mul_add, dist_add st tu]
  obtain ⟨hs,hu⟩ := tight (dist_triangle ..) (lip ..) (lip ..) h.ge eq
  exact ⟨hs,hu,dist_add_dist_eq_iff.mp (by rw [hs, hu, eq, h])⟩

private lemma tight_end (ha : 0 ≤ a) (cf : Continuous f)
    (start : ∀ᶠ t in 𝓝 0, dist (f 0) (f t) = a * dist 0 t)
    (mid : ∀ t : I, 0 < t → t < 1 →
      ∀ᶠ z : I × I in 𝓝 (t,t), dist (f z.1) (f z.2) = a * dist z.1 z.2) :
    dist (f 0) (f 1) = a * dist (0:I) 1 := by
  rcases ha.eq_or_lt with h|apos
  · exact (lip 0 1).antisymm (by rw [← h, zero_mul]; exact dist_nonneg)
  let S := {t | dist (f 0) (f t) = a * dist 0 t}
  have cl : IsClosed S := isClosed_eq (continuous_const.dist cf)
    (continuous_const.mul (continuous_const.dist continuous_id))
  refine (cl.inter (isClosed_Icc (a := 0) (b := 1))).Icc_subset_of_forall_mem_nhdsWithin
    start.self_of_nhds ?_ (right_mem_Icc.mpr unitInterval.nonneg')
  rintro t ⟨(ht : dist (f 0) (f t) = _),nt,lt⟩
  rcases nt.eq_or_lt with rfl|pos
  · exact nhdsWithin_le_nhds start
  have m := mid t pos lt
  rw [nhds_prod_eq] at m
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos⟩
  obtain ⟨s,hs,st⟩ := ((m.curry.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin)).exists
  obtain ⟨-,eq,seg⟩ := tight_segment lip unitInterval.nonneg' st.le ht
  have ne : f s ≠ f t := dist_pos.mp (by rw [eq]; exact mul_pos apos (dist_pos.mpr st.ne))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu (tu : t < u)
  obtain ⟨-,eq',seg'⟩ := tight_segment lip st.le tu.le hu
  show dist (f 0) (f u) = _
  rw [← dist_add_dist_eq_iff.mpr (seg.trans_expand_right seg' ne), ht, eq', ← mul_add,
      dist_add nt tu.le]

private lemma tight_dev (h : dist (f 0) (f 1) = a * dist (0:I) 1) (z : f 0 = 0) (t : I) :
    f t = (t : ℝ) • f 1 := by
  have s : (0 : I) ≤ t := unitInterval.nonneg'
  have u : t ≤ 1 := unitInterval.le_one'
  obtain ⟨hs,hu,-⟩ := tight_segment lip s u h
  have e : f t = AffineMap.lineMap (f 0) (f 1) (t : ℝ) := by
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · rw [hs, h, dist_eq s, dist_eq (s.trans u)]; simp [mul_comm]
    · rw [hu, h, dist_eq u, dist_eq (s.trans u)]; simp [mul_comm]
  simpa [z, AffineMap.lineMap_apply_module] using e

end euclidean

section geodesic

lemma straight_if_cost {p : Path x y} (h : α.Cost p ‖α.c.ev (mk p)‖) : α.Straight p := by
  intro t
  rw [← dev_one]
  exact tight_dev h (by simp [dev_zero, dev_one, Subtype.dist_eq]) (dev_zero ..) t

structure Geodesic (p : Path x y) (a : ℝ) : Prop where
  intro ::
  cost : α.Cost p a
  length : α.length (mk p) = a

namespace Geodesic

variable {α} {p : Path x y} {a} (h : Geodesic α p a)
include h

lemma nonneg : 0 ≤ a := cost_nonneg h.cost

lemma cast {x' y'} (hx : x' = x) (hy : y' = y) : Geodesic α (p.cast hx hy) a := by
  subst x' y'; exact h

lemma subpath (s u : I) : Geodesic α (p.subpath s u) (a * dist s u) := by
  refine ⟨cost_subpath h.cost s u, ?_⟩
  let P s u := α.length (mk (p.subpath s u)) = a * dist s u
  have start : P 0 1 := by
    simp [P, Subtype.dist_eq, length_cast, h.length]
  have key {s t u} (st : s ≤ t) (tu : t ≤ u) (e : P s u) : P s t ∧ P t u := by
    apply tight _ (length_le (cost_subpath h.cost s t)) (length_le (cost_subpath h.cost t u))
      (le_of_eq (Eq.symm e)) (by rw [← mul_add, dist_add st tu])
    rw [← mk_sub_trans_sub p s t u]
    exact length_trans ..
  have ordered {s u} (su : s ≤ u) : P s u :=
    (key su unitInterval.le_one' (key unitInterval.nonneg' unitInterval.le_one' start).2).1
  rcases le_total s u with l|l
  · exact ordered l
  · rw [← Path.symm_subpath p u s, mk_symm, length_symm, dist_comm]
    exact ordered l

lemma front_geo (t : I) : Geodesic α (front p t) (a * dist 0 t) :=
  (h.subpath 0 t).cast _ _

lemma back_geo (t : I) : Geodesic α (back p t) (a * dist t 1) :=
  (h.subpath t 1).cast _ _

lemma straight (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks) : α.Straight p := by
  have f {s t : I} (e : α.length (mk (p.subpath s t)) = ‖α.c.ev (mk (p.subpath s t))‖) :
      dist (α.dev p s) (α.dev p t) = a * dist s t := by
    rw [dist_comm, dist_eq_norm, ← ev_subpath, ← e, (h.subpath s t).length]
  intro t
  rw [← dev_one]
  apply tight_dev h.cost _ (dev_zero ..)
  apply tight_end h.cost h.nonneg (α.continuous_dev _)
  · obtain ⟨U,u,m⟩ := locally_length α (p 0)
    filter_upwards [small_sub' p 0 u] with s hs using f (m _ hs)
  · intro t pos lt
    obtain ⟨U,u,m⟩ := locally_length_reg α (hi t pos lt)
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (small_sub p t u)]
      with z hz using f (m _ (range_subset_iff.mpr hz))

end Geodesic

lemma exists_geodesic (p : πpath x y) :
    ∃ q, mk q = p ∧ Geodesic α q (α.length p) := by
  obtain ⟨q,rfl,h⟩ := exists_length α p
  exact ⟨_, rfl, h, rfl⟩

lemma exists_geo_d (x y : B.X) : ∃ p : Path x y, Geodesic α p (α.d x y) := by
  obtain ⟨q,h⟩ := exists_d α x y
  obtain ⟨p,-,k⟩ := exists_geodesic α q
  exact ⟨p,h ▸ k⟩

lemma exists_length_split (p : πpath x y) {a} (ha : 0 ≤ a) (hle : a ≤ α.length p) :
    ∃ (z : B.X) (q : πpath x z) (r : πpath z y),
      q.trans r = p ∧ α.length q = a ∧ α.length r = α.length p - a := by
  obtain ⟨p,rfl,h⟩ := exists_geodesic α p
  let b := α.length (mk p)
  have hb : 0 ≤ b := length_nonneg ..
  let t : I := ⟨a / b, div_nonneg ha hb, div_le_one_of_le₀ hle hb⟩
  have k : b * (t : ℝ) = a := by
    rcases hb.eq_or_lt with e|l
    · rw [← e, zero_mul]
      exact ha.antisymm (hle.trans_eq e.symm)
    · exact mul_div_cancel₀ _ l.ne'
  refine ⟨_, _, _, front_back p t, ?_, ?_⟩
  · simpa [dist_eq unitInterval.nonneg'] using (h.front_geo t).length.trans (by
      simpa [dist_eq unitInterval.nonneg'] using k)
  · rw [(h.back_geo t).length]
    change b * _ = b - _
    rw [dist_eq unitInterval.le_one', mul_sub, k]
    simp

end geodesic

section unique

variable {α} {p : Path x y} {q : Path x z}

lemma dev_unique (h : α.dev p = α.dev q)
    (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks)
    (hg : x ∉ B.marks ∨ p =ᶠ[𝓝 0] q) :
    ∀ t, p t = q t := by
  let S := {t | p t = q t}
  have cl : IsClosed S := isClosed_eq p.continuous q.continuous
  intro u
  refine (cl.inter (isClosed_Icc (a := 0) (b := 1))).Icc_subset_of_forall_mem_nhdsWithin
    (show p 0 = q 0 by simp) ?_ (show u ∈ Icc 0 1 from ⟨unitInterval.nonneg', unitInterval.le_one'⟩)
  rintro t ⟨(ht : p t = q t),nt,lt⟩
  apply nhdsWithin_le_nhds
  by_cases m : p t ∈ B.marks
  · rcases nt.eq_or_lt with rfl|pos
    · exact hg.resolve_left (by simpa using m)
    · exact (hi t pos lt m).elim
  obtain ⟨e,he,-,k⟩ := α.regular_chart m
  filter_upwards [small_sub' p t (e.open_source.mem_nhds he),
    small_sub' q t (e.open_source.mem_nhds (ht ▸ he))] with u hp hq
  apply e.injOn (hp (p.subpath t u).target_mem_range) (hq (q.subpath t u).target_mem_range)
  suffices e (p u) - e (p t) = e (q u) - e (p t) from sub_left_inj.mp this
  rw [← k _ hp, ev_subpath, h, ← ev_subpath, k _ hq, ht]

lemma straight_unique_reg (hp : α.Straight p) (hq : α.Straight q)
    (hi : ∀ t : I, t < 1 → p t ∉ B.marks)
    (he : α.c.ev (mk p) = α.c.ev (mk q)) : ∀ t, p t = q t :=
  dev_unique (α := α) (funext fun _ => by rw [hp,hq,he]) (fun t _ => hi t)
    (.inl (by simpa using hi 0 zero_lt_one))

lemma straight_unique (hp : α.Straight p) (hq : α.Straight q)
    (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks)
    (hg : p =ᶠ[𝓝 0] q) : ∀ t, p t = q t := by
  suffices e : α.c.ev (mk p) = α.c.ev (mk q) from
    dev_unique (α := α) (funext fun _ => by rw [hp,hq,e]) hi (.inr hg)
  obtain ⟨D,-⟩ := disk α x univ_mem
  have ev : ∀ᶠ t in 𝓝 0, α.dev p t = α.dev q t := by
    have m := D.centered.nhds
    filter_upwards [small_sub' p 0 (by rwa [p.source]), small_sub' q 0 (by rwa [q.source]), hg]
      with t a b e
    unfold Raw.dev
    rw [D.centered.prim _ a, D.centered.prim _ b, e, p.source, q.source]
  have : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  obtain ⟨t,et,ht⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : I in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  rw [hp, hq] at et
  exact smul_right_injective ℂ (ne_of_gt (show (0:ℝ) < t from ht)) et

end unique

end GeometryProof
end OAI.NumberTheory.Transcendence.Arcs.Surface
