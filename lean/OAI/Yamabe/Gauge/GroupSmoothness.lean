module

public import OAI.Yamabe.Gauge.FiberOperations
public import OAI.Yamabe.Gauge.LieGroupData
public import OAI.Yamabe.Manifolds.Bundle.SobolevSections
public import OAI.Yamabe.Sobolev.MixedBasic
public import OAI.Yamabe.Manifolds.Bundle.SobolevMaps
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Smoothness criterion and topology

The mixed regularity of a gauge-valued family, computed in bundle frames,
is equivalent to that of the corresponding matrix family. This is proved
using a fiberwise tube (assumed here, constructed separately). By the global
Sobolev theory for vector bundles, this characterizes smoothness into the gauge group.

The matrix embedding also gives us topological properties, in particular
second countability.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup.MatrixModel
open Yamabe.Manifolds Yamabe.Monopole
open Filter Topology
open scoped Yamabe.NormedInstances
open Yamabe.Sobolev

sobDomain X

abbrev matrices (B : Bundle X SpinGaugeGroup) := B.positiveSpinors.hom B.positiveSpinors

variable [CompactSpace X] {B : Bundle X SpinGaugeGroup} {m : ℕ} [HighOrder m]
  {T : Type} [TopologicalSpace T] [Space T]
  {n : ℕ∞} {s : Set T} {t : T}

namespace ProjectionNeighborhood
variable (τ : ProjectionNeighborhood) {x y : X} {A : MatrixSpace}

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] in
lemma mem_coord (hA : A ∈ τ.W) :
    ((matrices B).frame x y).symm A ∈ τ.W := by
  have := τ.stable (B.frame x y)⁻¹ hA
  rw [map_inv] at this
  exact this

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] in
lemma mem_of_coord (hA : ((matrices B).frame x y).symm A ∈ τ.W) :
    A ∈ τ.W := by
  rw [← ((matrices B).frame x y).apply_symm_apply A]
  exact τ.stable (B.frame x y) hA

omit [TopologicalSpace X] [Space X] [Domain X] [CompactSpace X] in
lemma r_coord (hA : A ∈ τ.W) :
    (B.frame x y)⁻¹ * τ.r A * B.frame x y =
      τ.r (((matrices B).frame x y).symm A) := by
  have := τ.equivariant (B.frame x y)⁻¹ hA
  rw [map_inv, inv_inv] at this
  exact this.symm

lemma sa (hA : A ∈ τ.W) : SmoothAt n τ.r A :=
  (τ.smooth.smoothAt (τ.isOpen.mem_nhds hA)).of_le le_top

omit [CompactSpace X] in
lemma hMixW_r {v : T → X → MatrixSpace}
    (hv : (matrices B).MixedSectionWithin n m v s t x)
    (h : v t x ∈ τ.W) :
    B.MixedMapWithin B n m (fun t x => τ.r (v t x)) s t x := by
  let v' (t : T) (y : X) := ((matrices B).frame x y).symm (v t y)
  change MixedRegularityWithin n m v' s t x at hv
  have h' : v' t x ∈ τ.W := τ.mem_coord h
  refine ⟨(hv.post (τ.sa h')).congr ?_⟩
  filter_upwards [hv.insert_self.continuousWithinAt.eventually (τ.isOpen.eventually_mem h')]
    with p hp
  exact τ.r_coord (τ.mem_of_coord hp)

omit [Domain X] [CompactSpace X] in
lemma hSm_r {v : X → MatrixSpace}
    (hv : (matrices B).SmoothSection n v)
    (h : ∀ x, v x ∈ τ.W) :
    B.SmoothBundleMap B n (fun x => τ.r (v x)) := by
  intro x
  let v' (y : X) := ((matrices B).frame x y).symm (v y)
  have hv' : SmoothAt n v' x := hv x
  have h' : v' x ∈ τ.W := τ.mem_coord (h x)
  exact ((τ.sa h').comp hv').congr_of_eventuallyEq
    (.of_forall fun y => τ.r_coord (h y))

end ProjectionNeighborhood

variable [Nonempty ProjectionNeighborhood] {u : T → X → SpinGaugeGroup} {x : X}

omit [CompactSpace X] [Nonempty ProjectionNeighborhood] in
lemma vMixW_mat
    (hu : B.MixedMapWithin B n m u s t x) :
    (matrices B).MixedSectionWithin n m (fun t x => matrix (u t x)) s t x :=
  (hu.push SpinGaugeGroup.pos).mixedSectionWithin

omit [CompactSpace X] in
lemma vMixW_mat_iff (hrot : ∀ t x, SpinGaugeGroup.rot (u t x) = 1) :
    (matrices B).MixedSectionWithin n m (fun t x => matrix (u t x)) s t x ↔
      B.MixedMapWithin B n m u s t x := by
  refine ⟨fun hu => ?_, vMixW_mat⟩
  obtain ⟨τ⟩ := ‹Nonempty ProjectionNeighborhood›
  exact (τ.hMixW_r hu (τ.mem _ (hrot t x))).congr
    (.of_forall fun p => (τ.left _ (hrot p.1 p.2)).symm)

variable [Fact (B.Regular ⊤)]

omit [Domain X] [CompactSpace X] [Nonempty ProjectionNeighborhood] in
lemma good_matrices : (matrices B).Regular ⊤ :=
  (Fact.out : B.Regular ⊤).push matrixAction

omit [Domain X] [CompactSpace X] [Nonempty ProjectionNeighborhood] in
lemma regular_gaugeAlgebraBundle : B.gaugeAlgebraBundle.Regular ⊤ :=
  (Fact.out : B.Regular ⊤).push SpinGaugeGroup.adGauge

lemma smoothWithin_iff {f : T → SobolevGaugeGroup B m} :
    SmoothWithin n f s t ↔ ∀ x, B.MixedMapWithin B n m (fun t => (f t).val) s t x := by
  rw [smoothWithin_iff_matrix, Bundle.smoothWithin_iff_mixedSectionWithin good_matrices]
  exact forall_congr' fun _ => vMixW_mat_iff (fun t => (f t).rot)

lemma mixedMap_id (g : SobolevGaugeGroup B m) (x : X) :
    B.MixedMap B ⊤ m val g x :=
  smoothWithin_iff.mp smoothWithin_id x

lemma smooth_gaugeGroup {f : T → SobolevGaugeGroup B m}
    (h : ∀ t x, B.MixedMap B n m (fun t => (f t).val) t x) :
    Smooth n f :=
  fun t => smoothWithin_iff.mpr (h t)

omit [Nonempty ProjectionNeighborhood] in
lemma eventually_sobolevGauge
    (hu : ∀ x, B.MixedMapWithin B n m u s t x)
    (hrot : ∀ᶠ t in 𝓝[insert t s] t, ∀ x, SpinGaugeGroup.rot (u t x) = 1) :
    ∀ᶠ t in 𝓝[insert t s] t, SobolevGauge B m (u t) := by
  have h := ((Bundle.mixedSectionWithin_iff good_matrices).mp (fun x => vMixW_mat (hu x))).1
  filter_upwards [hrot, h] with t ht ht'
  exact ⟨ht, ht'⟩

omit [Nonempty ProjectionNeighborhood] in
lemma of_mixedMap
    (hu : ∀ x, B.MixedMap B n m u t x)
    (hrot : ∀ x, SpinGaugeGroup.rot (u t x) = 1) :
    SobolevGauge B m (u t) :=
  ⟨hrot, ((Bundle.mixedSection_iff good_matrices).mp
    (fun x => vMixW_mat (hu x))).1.self_of_nhds⟩

lemma sobolevGauge_iff {w : X → SpinGaugeGroup} (hrot : ∀ x, SpinGaugeGroup.rot (w x) = 1) :
    SobolevGauge B m w ↔ ∀ x, B.MixedMap B ⊤ m (fun (_ : ℝ) => w) 0 x :=
  ⟨fun hw => smoothWithin_iff.mp (smoothWithin_const (y := mk w hw)), fun hw => of_mixedMap hw hrot⟩

variable (B m)

omit [Domain X] [CompactSpace X] [HighOrder m] [Fact (B.Regular ⊤)] in
lemma matrix_closed : IsClosedEmbedding (SobolevGaugeGroup.matrix : SobolevGaugeGroup B m → _) := by
  have hinj : Function.Injective (SobolevGaugeGroup.matrix : SobolevGaugeGroup B m → _) := by
    intro g h he
    obtain ⟨τ⟩ := ‹Nonempty ProjectionNeighborhood›
    refine ext fun x => ?_
    have hm : matrix (g x) = matrix (h x) := congrFun (congrArg HilbertSections.val he) x
    rw [← τ.left _ (g.rot x), hm, τ.left _ (h.rot x)]
  refine ⟨⟨isInducing_matrix, hinj⟩, ?_⟩
  let S := matrix '' {g | SpinGaugeGroup.rot g = 1}
  have hc : IsClosed S :=
    ((isClosed_eq SpinGaugeGroup.rot.smooth.continuous continuous_const).isCompact.image
      smooth_mat.continuous).isClosed
  have hr : Set.range (SobolevGaugeGroup.matrix : SobolevGaugeGroup B m → _) =
      ⋂ x, (fun A : (matrices B).SobolevSections m => A x) ⁻¹' S := by
    ext A
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨g, rfl⟩ x
      exact ⟨_, g.rot x, rfl⟩
    · intro h
      change ∀ x, ∃ g, SpinGaugeGroup.rot g = 1 ∧ matrix g = A x at h
      choose u hrot hm using h
      have hs : (matrices B).SobolevSection m (fun x => matrix (u x)) := by
        rw [show (fun x => matrix (u x)) = A.val from funext hm]
        exact A.property
      exact ⟨mk u ⟨hrot, hs⟩, HilbertSections.ext hm⟩
  rw [hr]
  exact isClosed_iInter fun x => hc.preimage (HilbertSections.eval x).continuous

omit [Nonempty ProjectionNeighborhood] in
lemma second : SecondCountableTopology (SobolevGaugeGroup B m) :=
  letI := Bundle.secondCountableTopology_H m (good_matrices (B := B))
  isInducing_matrix.secondCountableTopology

variable {B m}

omit [Nonempty ProjectionNeighborhood] in
lemma mixedSection_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : VectorBundle X E} (hV : V.Regular ⊤) (v : V.SobolevSections m) (x : X) :
    V.MixedSection ⊤ m (fun w : V.SobolevSections m => w.val) v x :=
  (Bundle.smoothAt_iff_mixedSection hV).mp smoothAt_id x

omit [Nonempty ProjectionNeighborhood] in
lemma v_continuousAt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : VectorBundle X E} (hV : V.Regular ⊤) (v : V.SobolevSections m) (x : X) :
    ContinuousAt (fun p : V.SobolevSections m × X => (V.frame x p.2).symm (p.1 p.2)) (v, x) :=
  MixedRegularity.continuousAt (mixedSection_id hV v x)

omit [Nonempty ProjectionNeighborhood] in
lemma ProjectionNeighborhood.isOpen_glo (τ : ProjectionNeighborhood) :
    IsOpen {v : (matrices B).SobolevSections m | ∀ x, v x ∈ τ.W} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  change ∀ᶠ w in 𝓝 v, ∀ x, w x ∈ τ.W
  apply tube_lemma
  intro x
  have hx : ((matrices B).frame x x).symm (v x) ∈ τ.W :=
    τ.mem_coord (hv x)
  exact ((v_continuousAt good_matrices v x).eventually (τ.isOpen.eventually_mem hx)).mono
    fun _ hp => τ.mem_of_coord hp

end Yamabe.Gauge.SobolevGaugeGroup.MatrixModel

end
end
end OAI

namespace OAI

/-!
# Lie structure

We verify all laws of `LieGroupLaws` for the gauge group under the necessary hypotheses.
The group operations and exponential follow easily from the mixed regularity criterion,
while the argument for a local logarithm also needs uniformity over the base via compactness.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup.MatrixModel
open Yamabe.Manifolds Yamabe.Monopole
open Filter Topology
open scoped Yamabe.NormedInstances
open Yamabe.Sobolev

sobDomain X
variable [Nonempty ProjectionNeighborhood] [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
  (m : ℕ) [HighOrder m]

private lemma sobolev_one : SobolevGauge B m 1 :=
  (sobolevGauge_iff (fun _ => map_one _)).mpr fun _ => Bundle.mixedMapWithin_one

/-- Stand-in for the identity (not yet constructed). -/
private abbrev unitGauge : SobolevGaugeGroup B m := mk _ (sobolev_one B m)

variable {B m}

private lemma mixedMap_mul (p : SobolevGaugeGroup B m × SobolevGaugeGroup B m) (x : X) :
    B.MixedMap B ⊤ m (fun q => q.1.val * q.2.val) p x :=
  (smoothWithin_iff.mp smoothWithin_fst x).mul (smoothWithin_iff.mp smoothWithin_snd x)

private lemma sobolev_mul (g h : SobolevGaugeGroup B m) :
    SobolevGauge B m (g.val * h.val) := by
  refine (of_mixedMap (mixedMap_mul (g, h)) ?_ : _)
  intro x
  change SpinGaugeGroup.rot (g x * h x) = 1
  rw [map_mul, g.rot, h.rot, mul_one]

private lemma mixedMap_inv (g : SobolevGaugeGroup B m) (x : X) :
    B.MixedMap B ⊤ m (fun h => h.val⁻¹) g x :=
  (mixedMap_id g x).inv

private lemma sobolev_inv (g : SobolevGaugeGroup B m) :
    SobolevGauge B m g.val⁻¹ := by
  refine (of_mixedMap (mixedMap_inv g) ?_ : _)
  intro x
  change SpinGaugeGroup.rot ((g x)⁻¹) = 1
  rw [map_inv, g.rot, inv_one]

omit [TopologicalSpace X] [Space X] [Domain X] [Nonempty ProjectionNeighborhood] [CompactSpace X] [Fact (B.Regular ⊤)]
    in
private lemma ga_coord (x y : X) :
    (B.gaugeAlgebraBundle.frame x y).symm = SpinGaugeGroup.adGauge ((B.frame x y)⁻¹) := by rw [map_inv]; rfl

omit [Nonempty ProjectionNeighborhood] in
private lemma mixedMap_exp (ξ : B.gaugeAlgebraBundle.SobolevSections m) (x : X) :
    B.MixedMap B ⊤ m (fun η y => expGA (η y)) ξ x := by
  have h : MixedRegularity ⊤ m (fun η y => (B.gaugeAlgebraBundle.frame x y).symm (η y)) ξ x :=
    mixedSection_id regular_gaugeAlgebraBundle ξ x
  refine ⟨(h.post ((smooth_expGA.of_le le_top) _)).congr ?_⟩
  exact .of_forall fun p => by rw [ga_coord, expGA_equivariant, inv_inv]

omit [Nonempty ProjectionNeighborhood] in
private lemma sobolev_exp (ξ : B.gaugeAlgebraBundle.SobolevSections m) :
    SobolevGauge B m (fun x => expGA (ξ x)) :=
  of_mixedMap (mixedMap_exp ξ) (fun _ => rot_expGA _)

private abbrev expGauge (ξ : B.gaugeAlgebraBundle.SobolevSections m) : SobolevGaugeGroup B m :=
    mk _ (sobolev_exp ξ)

private lemma smooth_expGG : Smooth ⊤
    (expGauge : B.gaugeAlgebraBundle.SobolevSections m → SobolevGaugeGroup B m) :=
  smooth_gaugeGroup mixedMap_exp

/-- A small gauge is uniformly close to the identity in all fibers,
even though we use arbitrary reference frames. -/
lemma small_gauge (u : SobolevGaugeGroup B m) (hu : ∀ x, u x = 1)
    {P : SpinGaugeGroup → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ g in 𝓝 u, ∀ x, P (g x) := by
  apply tube_lemma
  intro x
  have hc := (MixedRegularity.continuousAt (mixedMap_id u x).frame).tendsto
  have hc' : Tendsto (fun p : SobolevGaugeGroup B m × X =>
      (B.frame x p.2)⁻¹ * p.1 p.2 * B.frame x p.2) (𝓝 (u, x)) (𝓝 1) := by
    simpa only [hu, mul_one, inv_mul_cancel] using hc
  filter_upwards [hc'.eventually (conj_small h)] with p hp
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hp (B.frame x p.2)

omit [Nonempty ProjectionNeighborhood] in
private lemma small_ga {P : GaugeAlgebra → Prop} (h : ∀ᶠ v in 𝓝 0, P v) :
    ∀ᶠ ξ : B.gaugeAlgebraBundle.SobolevSections m in 𝓝 0, ∀ x, P (ξ x) := by
  apply tube_lemma
  intro x
  have hc := (v_continuousAt regular_gaugeAlgebraBundle (0 : B.gaugeAlgebraBundle.SobolevSections m) x).tendsto
  rw [show ((B.gaugeAlgebraBundle.frame x x).symm ((0 : B.gaugeAlgebraBundle.SobolevSections m) x)) = 0 from map_zero _] at hc
  filter_upwards [hc.eventually (adGauge_small h)] with p hp
  have := hp (B.frame x p.2)
  change P ((B.gaugeAlgebraBundle.frame x p.2) _) at this
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

lemma log_spec (u : SobolevGaugeGroup B m) (hu : ∀ x, u x = 1) :
    SmoothAt ⊤ logField u ∧
    ∀ᶠ g in 𝓝 u, ∀ x, logField g x = logGA (g x) := by
  let L (g : SobolevGaugeGroup B m) (x : X) := logGA (g x)
  have hm (x : X) : B.gaugeAlgebraBundle.MixedSection ⊤ m L u x := by
    have hL : SmoothAt (⊤ + m) logGA ((B.frame x x)⁻¹ * u x * B.frame x x) := by
      rw [hu, mul_one, inv_mul_cancel]
      exact smoothAt_logGA.of_le le_top
    refine MixedRegularity.congr ((mixedMap_id u x).frame.post hL) ?_
    filter_upwards [(continuous_fst.tendsto (u, x)).eventually
      (small_gauge u hu logGA_equivariant)] with p hp
    rw [ga_coord]
    simpa only [inv_inv] using (hp p.2 (p.1.rot p.2) (B.frame x p.2)⁻¹).symm
  obtain ⟨he, hs⟩ := (Bundle.mixedSection_iff regular_gaugeAlgebraBundle).mp hm
  exact ⟨hs, he.mono fun _ hg => congrFun (Bundle.val_toSobolev hg)⟩

variable (B m)

theorem cert : LieGroupLaws B m where
  one := sobolev_one B m
  mul := sobolev_mul
  inv := sobolev_inv
  exp := sobolev_exp
  smooth_mul := smooth_gaugeGroup mixedMap_mul
  smooth_inv := smooth_gaugeGroup mixedMap_inv
  smooth_exp := smooth_expGG
  smoothAt_log := (log_spec (unitGauge B m) (fun _ => rfl)).1
  log_exp := by
    have hu : ∀ x, expGauge (0 : B.gaugeAlgebraBundle.SobolevSections m) x = 1 := fun _ => Lie.exp_zero SpinGaugeGroup
    filter_upwards [
      (smooth_expGG.continuous.tendsto (0 : B.gaugeAlgebraBundle.SobolevSections m)).eventually (log_spec _ hu).2,
      small_ga (B := B) (m := m) logGA_expGA] with ξ h h'
    exact HilbertSections.ext fun x => (h x).trans (h' x)
  exp_log := by
    have hu : ∀ x, unitGauge B m x = 1 := fun _ => rfl
    filter_upwards [(log_spec _ hu).2, small_gauge _ hu expGA_logGA] with g h h'
    exact ext fun x => (congrArg expGA (h x)).trans (h' x (g.rot x))
  smooth_eval x g := (mixedMap_id g x).left
  matrix_closed := matrix_closed B m
  second := second B m

end Yamabe.Gauge.SobolevGaugeGroup.MatrixModel

end

end

end OAI
