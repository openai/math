module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiskWalk
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LipschitzDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LipschitzComposition
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FlatInterpolation

/-!
# Inside one walking disk
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

section
variable {k : Kind} {x : k.Plane} {r : ℝ}

local notation "D" => closedBall (0 : ℂ) 1

lemma has_rim [QuotientMetricLaws] (x : k.Plane) (hr : 0 < r) : ∃ c, Rim x r c :=
  let ⟨c, h1,h2,h3,h4⟩ := QuotientMetricLaws.disk x hr
  ⟨c, h1,h2,h3,h4⟩

section

variable [Keel]

lemma wear_plane (k : Kind) : ∃ g : ConformalMetric k.Plane, g.InducesLocalDistance :=
  let ⟨g,hg⟩ := Keel.plane_gown k
  ⟨g, fun _ => Eventually.of_forall fun _ => (Keel.d_eq hg _ _).symm⟩

lemma tile_LL (c : Tile k.Plane) : LocallyLipschitzOn c.source c := by
  obtain ⟨g,hg⟩ := wear_plane k
  intro z hz
  rw [c.open_source.nhdsWithin_eq hz]
  exact (hg.pitch c hz).exists_lip

lemma tile_inv_LL (c : Tile k.Plane) : LocallyLipschitzOn c.target c.symm := by
  obtain ⟨g,hg⟩ := wear_plane k
  intro y hy
  rw [c.open_target.nhdsWithin_eq hy]
  exact (hg.pitch_symm c hy).exists_lip

end

namespace Rim

variable {c : Tile k.Plane} (hc : Rim x r c)
include hc

lemma tar : Metric.closedBall x r ⊆ c.target := by
  rw [← hc.closedBall]
  exact image_subset_iff.mpr <| fun _ hz => c.map_source (hc.sub hz)

lemma fwd : MapsTo c D (Metric.closedBall x r) :=
  mapsTo_iff_image_subset.mpr hc.closedBall.le

lemma bwd : MapsTo c.symm (Metric.closedBall x r) D := by
  rw [← hc.closedBall]
  rintro _ ⟨z,hz,rfl⟩
  rwa [c.left_inv (hc.sub hz)]

lemma open_bwd : MapsTo c.symm (ball x r) (ball 0 1) := by
  intro y hy
  have hy' := ball_subset_closedBall hy
  rcases (mem_closedBall.mp (hc.bwd hy')).lt_or_eq with hz|hz
  · exact hz
  have : y ∈ Metric.sphere x r := hc.sphere ▸
    ⟨_, hz, c.right_inv (hc.tar hy')⟩
  exact absurd (mem_sphere.mp this) (mem_ball.mp hy).ne

lemma side (z : Circle) : c z ∈ Metric.sphere x r :=
  hc.sphere ▸ ⟨_, z.property, rfl⟩

lemma rim_map {R} (h : r ≤ R) :
    ContinuousOn c D ∧ (∀ z ∈ ball 0 1, HolAt c z) ∧
    MapsTo c D (Metric.closedBall x R) :=
  ⟨c.continuousOn.mono hc.sub, fun _ hz => c.hol (hc.sub (ball_subset_closedBall hz)),
    hc.fwd.mono_right (closedBall_subset_closedBall h)⟩
lemma trace {X : Type*} [MetricSpace X] {f : k.Plane → X} (hf : Continuous f) :
    ∃ u : C(Circle, X), ∀ z : Circle, u z = f (c z) :=
  ⟨⟨_,hf.comp (c.continuousOn.comp_continuous continuous_subtype_val
    (fun z : Circle => hc.sub (sphere_subset_closedBall z.property)))⟩, fun _ => rfl⟩

end Rim

variable {X : Type*} [MetricSpace X] [WSpace X]

structure Pool (x : k.Plane) (r : ℝ) (f w : k.Plane → X) : Prop where
  weakHarmonic : WeakHarmonic w (closedBall x r)
  eq : EqOn w f (sphere x r)
  inner : LocallyLipschitz f → LocallyLipschitzOn (ball x r) w

variable [DiskSpace X] {f w : k.Plane → X}

lemma pool [Keel] [QuotientMetricLaws] (x : k.Plane) (hr : 0 < r) (hf : Continuous f) :
    ∃ w, Pool x r f w := by
  obtain ⟨c,hc⟩ := has_rim x hr
  obtain ⟨u,hu⟩ := hc.trace hf
  refine ⟨_, (weakHarmonic_iff_wHolo.mpr (wholo_fill u)).comp_hol
      (fun _ hy => c.hol_symm (hc.tar hy)) hc.bwd, ?_, fun hl => ?_⟩
  · rw [← hc.sphere]
    rintro _ ⟨z,hz,rfl⟩
    rw [Function.comp_apply, c.left_inv (hc.sub (sphere_subset_closedBall hz))]
    exact (fill_circle u (⟨z,hz⟩ : Circle)).trans (hu _)
  · have e : LocallyLipschitzOn D (f ∘ c) :=
      locallyLipschitzOn_iff_restrict.mpr (hl.comp ((tile_LL c).mono hc.sub).restrict)
    obtain ⟨L,hL⟩ := e.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    apply MeshCosts.ll_comp (locallyLipschitz_disk u (L := L) _)
      ((tile_inv_LL c).mono (ball_subset_closedBall.trans hc.tar)) hc.open_bwd
    intro z z'
    rw [hu, hu]
    exact hL (by simp) (by simp)

namespace Pool

variable (hw : Pool x r f w)
include hw

lemma center {φ : ℂ → k.Plane}
    (hh : ∀ z ∈ D, HolAt φ z) (hm : MapsTo φ D (closedBall x r))
    (hs : ∀ z : Circle, φ z ∈ sphere x r) (hx : φ 0 = x)
    (u : C(Circle, X)) (hu : ∀ z : Circle, u z = f (φ z)) :
    w x = wCenter u := by
  have e := (hw.weakHarmonic.pull_hol hh hm).eq_fill u fun z => (hw.eq (hs z)).trans (hu z).symm
  simpa [hx] using e (show (0 : ℂ) ∈ D from by simp)

lemma rim {c : Tile k.Plane} (hc : Rim x r c)
    (u : C(Circle, X)) (hu : ∀ z : Circle, u z = f (c z)) :
    w x = wCenter u :=
  hw.center (fun _ hz => c.hol (hc.sub hz)) hc.fwd hc.side hc.zero u hu

lemma hopeq [QuotientMetricLaws] (hr : 0 < r) (hf : Continuous f) :
    w x = hop r f x := by
  have : Nonempty X := ⟨w x⟩
  obtain ⟨c,hc⟩ := has_rim x hr
  obtain ⟨u,hu⟩ := hc.trace hf
  rw [hw.rim hc u hu, hop]
  symm
  have e : ∃ y, ∀ c, Rim x r c → ∀ u : C(Circle, X),
      (∀ z : Circle, u z = f (c z)) → y = wCenter u :=
    ⟨w x, fun _ hh => hw.rim hh⟩
  exact Classical.epsilon_spec e c hc u hu

end Pool

variable [Keel] [QuotientMetricLaws]

lemma hop_center (hf : Continuous f) (hr : 0 < r)
    {c} (hc : Rim x r c) (u : C(Circle, X))
    (hu : ∀ z : Circle, u z = f (c z)) : hop r f x = wCenter u := by
  obtain ⟨w,hw⟩ := pool x hr hf
  rw [← hw.hopeq hr hf, hw.rim hc u hu]

lemma hop_pre (hf : Continuous f) (a : k.Plane → k.Plane)
    (ha : Hol a) (hi : Isometry a) (hr : 0 < r) (x) :
    hop r (f ∘ a) x = hop r f (a x) := by
  obtain ⟨c,hc⟩ := has_rim x hr
  obtain ⟨w,hw⟩ := pool (a x) hr hf
  have cf := hf.comp hi.continuous
  obtain ⟨u,hu⟩ := hc.trace cf
  rw [hop_center cf hr hc u hu, ← hw.hopeq hr hf]
  symm
  refine hw.center (fun z hz => (ha _).comp z (c.hol (hc.sub hz))) ?_ ?_ ?_ u hu
  · intro z hz
    rw [mem_closedBall, Function.comp_apply, hi.dist_eq]
    exact hc.fwd hz
  · intro z
    rw [mem_sphere, Function.comp_apply, hi.dist_eq]
    exact hc.side z
  · rw [Function.comp_apply,hc.zero]

lemma hop_dist (hf : Continuous f) {g : k.Plane → X} (hg : Continuous g)
    (hr : 0 < r) {M : ℝ} (h : ∀ y ∈ sphere x r, dist (f y) (g y) ≤ M) :
    dist (hop r f x) (hop r g x) ≤ M := by
  obtain ⟨c,hc⟩ := has_rim x hr
  obtain ⟨u,hu⟩ := hc.trace hf
  obtain ⟨v,hv⟩ := hc.trace hg
  rw [hop_center hf hr hc u hu, hop_center hg hr hc v hv]
  refine (lipschitz_wCenter.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le_iff_of_nonempty]
  intro z
  rw [hu,hv]
  exact h _ (hc.side z)

universe u

lemma hop_modulus (q : k.Plane) (R : ℝ) (hr : 0 < r) :
    ∃ L : ℝ, 0 < L ∧ ∀ {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
      {f : k.Plane → X}, Continuous f →
      ∀ x ∈ closedBall q R, ∀ y ∈ closedBall q R,
        ∀ M : ℝ, (∀ z ∈ closedBall q (R+r), ∀ w ∈ closedBall q (R+r),
          dist z w ≤ L * dist x y → dist (f z) (f w) ≤ M) →
        dist (hop r f x) (hop r f y) ≤ M := by
  obtain ⟨a,ha,h⟩ := QuotientMetricLaws.move
  refine ⟨a * Real.exp (a*r), by positivity, ?_⟩
  intro X _ _ _ f hf x hx y hy M b
  obtain ⟨φ,hh,-,hi,rfl,d⟩ := h x y
  rw [← hop_pre hf φ hh hi hr]
  have m : ∀ x' ∈ closedBall q R, ∀ z : k.Plane, dist z x' = r → z ∈ closedBall q (R+r) := by
    intro x' hx' z e
    exact (dist_triangle _ x' _).trans (by linarith [mem_closedBall.mp hx'])
  refine hop_dist hf (hf.comp hi.continuous) hr fun z hz =>
    b z (m _ hx _ hz) (φ z) (m _ hy _ ((hi.dist_eq _ _).trans hz)) ?_
  simpa only [dist_comm x z, mem_sphere.mp hz] using d z

lemma hop_lip (hf : LocallyLipschitz f) (hr : 0 < r) :
    LocallyLipschitz (hop r f) := by
  let := Keel.proper k
  intro x
  obtain ⟨L,hL,b⟩ := hop_modulus x 1 hr
  obtain ⟨C,hC⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x (1+r))
  exact ⟨⟨C*L,by positivity⟩, _, closedBall_mem_nhds x one_pos, LipschitzOnWith.of_dist_le_mul
    fun y hy z hz => b hf.continuous y hy z hz _ fun _ hw _ hw' h =>
      (hC.dist_le_mul _ hw _ hw').trans (by
        change _ ≤ C*L*_
        rw [mul_assoc]
        gcongr)⟩

end

namespace Stability

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {k : Kind}

section
variable {E : Type*} [MetricSpace E]

@[expose] def CalmFamily (f : ∀ i, E → X i) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ i, dist (f i y) (f i x) < ε

namespace CalmFamily

variable {f : ∀ i, E → X i} (hf : CalmFamily f)
include hf

lemma each (i : ι) : Continuous (f i) := continuous_iff_continuousAt.mpr fun x =>
  Metric.tendsto_nhds.mpr fun ε he => (hf x ε he).mono fun _ h => h i

lemma comp {D : Type*} [MetricSpace D] {a : D → E} (ha : Continuous a) :
    CalmFamily (fun i => f i ∘ a) := fun x ε he =>
  (ha.tendsto x).eventually (hf _ ε he)

lemma ucNear {K : Set E} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist x y < δ → ∀ i, dist (f i x) (f i y) < ε := by
  obtain ⟨δ,hδ,d⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds hK
    (U := fun x => {y | ∀ i, dist (f i y) (f i x) < ε/2})
    (fun x _ => hf x _ (half_pos he))
  refine ⟨δ,hδ, fun x hx y hxy i => ?_⟩
  obtain ⟨z,hz⟩ := d x hx
  have e : dist x x < δ := by simpa
  linarith [dist_triangle_right (f i x) (f i y) (f i z), hz (a := x) e i, hz (a := y) hxy i]

end CalmFamily

lemma calm_of_cont [Finite ι] {f : ∀ i, E → X i}
    (hf : ∀ i, Continuous (f i)) : CalmFamily f :=
  fun _ _ he => eventually_all.mpr fun i => Metric.tendsto_nhds.mp ((hf i).tendsto _) _ he

end

variable [∀ i, WSpace (X i)] {f : ∀ i, k.Plane → X i}

lemma calm_hop [Keel] [QuotientMetricLaws] [∀ i, DiskSpace (X i)] (hf : CalmFamily f)
    {r : ℝ} (hr : 0 < r) : CalmFamily (fun i => hop r (f i)) := by
  let := Keel.proper k
  intro x ε he
  obtain ⟨L,hL,b⟩ := hop_modulus x 1 hr
  obtain ⟨δ,hδ,d⟩ := hf.ucNear (isCompact_closedBall x (1+r)) (half_pos he)
  filter_upwards [closedBall_mem_nhds x zero_lt_one,
    ball_mem_nhds x (div_pos hδ hL)] with y hy dxy
  rw [mem_ball, lt_div_iff₀' hL] at dxy
  intro i
  exact (b (hf.each i) y hy x (mem_closedBall_self zero_le_one) (ε/2)
    (fun z hz w _ h => (d z hz w (h.trans_lt dxy) i).le)).trans_lt (half_lt_self he)

end Stability

open Stability

variable [Keel] [QuotientMetricLaws] {k : Kind}

section
variable {r : ℝ} {X : Type*} [MetricSpace X] [WSpace X] [DiskSpace X] {f : k.Plane → X}
lemma hop_cont (hf : Continuous f) (hr : 0 < r) : Continuous (hop r f) :=
  (calm_hop (calm_of_cont (fun _ : Unit => hf)) hr).each ()

omit [Keel] [QuotientMetricLaws] [DiskSpace X] in
lemma walk_succ (r : ℝ) (n : ℕ) (f : k.Plane → X) :
    walk r (n+1) f = hop r (walk r n f) :=
  Function.iterate_succ_apply' _ _ _

lemma walk_lip (hf : LocallyLipschitz f) (hr : 0 < r) (n : ℕ) :
    LocallyLipschitz (walk r n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [walk_succ]; exact hop_lip ih hr

lemma walk_cont (hf : Continuous f) (hr : 0 < r) (n : ℕ) :
    Continuous (walk r n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [walk_succ]; exact hop_cont ih hr

end

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)]
  [∀ i, DiskSpace (X i)] {Y : Type*} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
  {f : ∀ i, k.Plane → X i} {g : k.Plane → Y} (r : (∀ i, X i) → Y → Prop) {a : ℝ}

lemma walk_calm (hf : CalmFamily f) (hg : Continuous g)
    (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
      CalmFamily (fun i => u i) → (∀ z, r (fun i => u i z) (v z)) →
      r (fun i => wCenter (u i)) (wCenter v))
    (hl : ∀ x, r (fun i => f i x) (g x)) (ha : 0 < a) (n : ℕ) :
    CalmFamily (fun i => walk a n (f i)) ∧
    ∀ x, r (fun i => walk a n (f i) x) (walk a n g x) := by
  induction n with
  | zero => exact ⟨hf,hl⟩
  | succ n ih =>
    obtain ⟨hf',hl'⟩ := ih
    simp_rw [walk_succ]
    refine ⟨calm_hop hf' ha, fun x => ?_⟩
    obtain ⟨c,hc⟩ := has_rim x ha
    have hg' := walk_cont hg ha n
    choose u hu using fun i => hc.trace (hf'.each i)
    obtain ⟨v,hv⟩ := hc.trace hg'
    simp_rw [hop_center hg' ha hc v hv, fun i => hop_center (hf'.each i) ha hc _ (hu i)]
    refine hw _ _ ?_ (fun z => by simp_rw [hu,hv]; exact hl' _)
    obtain e : (fun i => ⇑(u i)) = fun i => walk a n (f i) ∘ (fun z : Circle => c z) :=
      funext fun i => funext (hu i)
    exact e.symm ▸ hf'.comp (c.continuousOn.comp_continuous continuous_subtype_val
      (fun z => hc.sub (sphere_subset_closedBall z.property)))

lemma walk_rule [Finite ι] (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
      (∀ z, r (fun i => u i z) (v z)) →
      r (fun i => wCenter (u i)) (wCenter v))
    (hl : ∀ x, r (fun i => f i x) (g x)) (ha : 0 < a) (n : ℕ) :
    ∀ x, r (fun i => walk a n (f i) x) (walk a n g x) :=
  (walk_calm r (calm_of_cont hf) hg (fun u v _ => hw u v) hl ha n).2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
