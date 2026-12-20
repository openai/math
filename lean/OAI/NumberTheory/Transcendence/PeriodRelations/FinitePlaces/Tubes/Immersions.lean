module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.MorseBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Patches for a complex immersion

At a point of complex dimension d, exhibit a patch for the Morse
vanishing lemma in degrees >d.
In holomorphic coordinates the norm squared has Hessian strictly
positive along a d-real-dimensional slice. The positivity persists
after perturbation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse
open Filter Topology Set Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev V (d : ℕ) := Fin d → ℝ

def pair (d : ℕ) : (V d × V d) ≃ₗ[ℝ] (Fin d → ℂ) where
  toFun x i := ⟨x.2 i, x.1 i⟩
  invFun y := (Complex.im ∘ y, Complex.re ∘ y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by funext; apply Complex.ext <;> simp

lemma plane (Q : QuadraticForm ℂ E) :
    ∃ e : (V (finrank ℂ E) × V (finrank ℂ E)) ≃L[ℝ] E,
      ∀ v, 0 ≤ (Q (e (0, v))).re := by
  classical
  obtain ⟨w, ⟨f⟩⟩ := Q.equivalent_weightedSumSquares
  let t := (f.trans (QuadraticForm.isometryEquivSumSquares w)).symm
  refine ⟨((pair _).trans (t.toLinearEquiv.restrictScalars ℝ)).toContinuousLinearEquiv, fun v => ?_⟩
  change 0 ≤ (Q (t (pair _ (0, v)))).re
  rw [t.map_app, QuadraticMap.weightedSumSquares_apply, Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [show pair _ (0, v) i = (v i : ℂ) by apply Complex.ext <;> rfl]
  split <;> simp [mul_self_nonneg]

lemma plane_pos (a : G) (B : E →L[ℂ] E →L[ℂ] G) :
    ∃ e : (V (finrank ℂ E) × V (finrank ℂ E)) ≃L[ℝ] E,
      ∀ v, 0 ≤ (⟪a, B (e (0, v)) (e (0, v))⟫_ℂ).re :=
  let L : LinearMap.BilinMap ℂ E G := {
    toFun v := (B v).toLinearMap
    map_add' x y := by rw [map_add]; rfl
    map_smul' x y := by rw [map_smul]; rfl }
  plane ((innerSL ℂ a).toLinearMap.compQuadraticMap L.toQuadraticMap)

attribute [local instance] InnerProductSpace.complexToReal

variable (f : E → G)

def D := fderiv ℂ f
def B := fderiv ℂ (D f)

/-- Velocity and acceleration along a line for a translated squared norm. -/
def vel (y : G) (z v : E) := 2 * ⟪f z - y, D f z v⟫_ℝ

def acc (y : G) (z v : E) := 2 * (⟪D f z v, D f z v⟫_ℝ + ⟪f z - y, B f z v v⟫_ℝ)

omit [FiniteDimensional ℂ E] in
lemma derivatives (y : G) {s : ℝ} {z : ℝ → E} {v : E} (hz : HasDerivAt z v s)
    (hf : ContDiffAt ℂ 2 f (z s)) :
    HasDerivAt (fun r => ‖f (z r) - y‖^2) (vel f y (z s) v) s ∧
    HasDerivAt (fun r => vel f y (z r) v) (acc f y (z s) v) s := by
  have h : ContDiffAt ℂ 1 (D f) (z s) := hf.fderiv_right le_rfl
  have d : HasDerivAt (fun r => f (z r) - y) (D f (z s) v) s :=
    (((hf.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hz).sub_const y
  have d' : HasDerivAt (fun r => D f (z r) v) (B f (z s) v v) s :=
    ((((ContinuousLinearMap.apply ℂ G v).hasFDerivAt).comp _ (h.differentiableAt (by decide)).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt _ hz
  rw [acc, add_comm]
  exact ⟨d.norm_sq, (d.inner ℝ d').const_mul 2⟩

omit [FiniteDimensional ℂ E] in
lemma continuous_acc (y : G) {T : Type} [TopologicalSpace T] {p : T} {z v : T → E}
    (hf : ContDiffAt ℂ 2 f (z p)) (hz : ContinuousAt z p) (hv : ContinuousAt v p) :
    ContinuousAt (fun x => acc f y (z x) (v x)) p := by
  have d : ContDiffAt ℂ 1 (D f) (z p) := hf.fderiv_right le_rfl
  have b : ContDiffAt ℂ 0 (B f) (z p) := d.fderiv_right (by simp)
  have j := (d.continuousAt.comp hz).clm_apply hv
  exact continuousAt_const.mul ((j.inner j).add
    (((hf.continuousAt.comp hz).sub continuousAt_const).inner
      (((b.continuousAt.comp hz).clm_apply hv).clm_apply hv)))

omit [FiniteDimensional ℂ E] in
lemma acc_smul (y : G) (z v : E) (r : ℝ) :
    acc f y z (r • v) = r^2 * acc f y z v := by
  simp only [acc, ContinuousLinearMap.map_smul_of_tower, smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma uniform {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {p : S} {K : Set T} (hK : IsCompact K)
    {P : S → T → Prop} (h : ∀ y ∈ K, ∀ᶠ z : S × T in 𝓝 (p, y), P z.1 z.2) :
    ∀ᶠ x in 𝓝 p, ∀ y ∈ K, P x y := by
  have sub : {p} ×ˢ K ⊆ interior {z : S × T | P z.1 z.2} := by
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨u, v, hu, -, hp, hv, hh⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior sub
  filter_upwards [hu.mem_nhds (hp (mem_singleton p))] with x hx y hy
  have := interior_subset (hh (show (x, y) ∈ _ from ⟨hx, hv hy⟩))
  exact this

abbrev Model (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  V (finrank ℂ E)

lemma stable {z : E} (hf : ContDiffAt ℂ 2 f z)
    (hi : Function.Injective (D f z))
    {N : Set E} (hN : N ∈ 𝓝 z) :
    ∃ (e : (Model E × Model E) ≃L[ℝ] E) (S : Set E),
      IsOpen S ∧ Convex ℝ S ∧ z ∈ S ∧ S ⊆ N ∧ (∀ x ∈ S, ContDiffAt ℂ 2 f x) ∧
      ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S, ∀ v,
        t * acc f y x (e (0, v)) ≤ acc f 0 x (e (0, v)) := by
  obtain ⟨e, he⟩ := plane_pos (f z) (B f z)
  let K := Metric.sphere (0 : Model E) 1
  have pos : ∀ᶠ x in 𝓝 z, ∀ v ∈ K, 0 < acc f 0 x (e (0, v)) := by
    refine uniform (isCompact_sphere _ _) (fun v hv =>
      (continuous_acc f 0 hf continuousAt_fst
        (e.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_snd))).eventually
          (lt_mem_nhds ?_))
    have vn : D f z (e (0, v)) ≠ 0 := fun h => by
      have h' := hi (h.trans (map_zero _).symm)
      have := congrArg Prod.snd (e.injective (h'.trans (map_zero _).symm))
      change v = 0 at this
      simp [this] at hv
    change 0 < acc f 0 z (e (0, v))
    rw [acc, sub_zero]
    exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr vn) (he v))
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((pos.and (hf.eventually (by decide))).and (eventually_mem_set.mpr hN))
  refine ⟨e, Metric.ball z r, Metric.isOpen_ball, convex_ball .., Metric.mem_ball_self hr,
    fun x hx => (h (Metric.ball_subset_closedBall hx)).2,
    fun x hx => (h (Metric.ball_subset_closedBall hx)).1.2, fun y => ?_⟩
  have bound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w ∈ Metric.closedBall z r ×ˢ K,
      t * acc f y w.1 (e (0, w.2)) < acc f 0 w.1 (e (0, w.2)) := by
    refine uniform ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) (fun w hw => ?_)
    have ct y : ContinuousAt
        (fun q : ℝ × E × Model E => acc f y q.2.1 (e (0, q.2.2))) ((0:ℝ), w) :=
      continuous_acc f y (h hw.1).1.2 continuousAt_snd.fst
        (e.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_snd.snd))
    exact (continuousAt_fst.mul (ct y)).eventually_lt (ct 0) ((zero_mul _).trans_lt
      ((h hw.1).1.1 w.2 hw.2))
  filter_upwards [bound] with t ht x hx v
  by_cases vh : v = 0
  · subst v
    rw [show e (0, 0) = 0 from map_zero e]
    simp [acc]
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ K := by simp [K, u, norm_smul, vh]
  rw [show (0, v) = ‖v‖ • ((0, u) : Model E × Model E) by simp [u, vh],
    map_smul, acc_smul, acc_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (ht (x, u) ⟨Metric.ball_subset_closedBall hx, hu⟩).le (sq_nonneg _)

omit [FiniteDimensional ℂ E] in
lemma convex_profile {e : (Model E × Model E) ≃L[ℝ] E} {S : Set E} (hc : Convex ℝ S)
    (hf : ∀ x ∈ S, ContDiffAt ℂ 2 f x)
    {y : G} {t : ℝ}
    (h : ∀ x ∈ S, ∀ v, t * acc f y x (e (0, v)) ≤ acc f 0 x (e (0, v)))
    (l : ℝ) (u : Model E) :
    Convex ℝ {v | e (u, v) ∈ S ∧ profile y t (f (e (u, v))) < l} := by
  refine convex_iff_segment_subset.mpr (fun a ha b hb => ?_)
  rw [segment_eq_image_lineMap]
  let z (s : ℝ) := e (u, AffineMap.lineMap a b s)
  let v := e (0, b-a)
  have eq (s : ℝ) : z s = AffineMap.lineMap (e (u, a)) (e (u, b)) s := by
    rw [AffineMap.lineMap_apply_module', ← map_sub, ← map_smul, ← map_add]
    refine congrArg e (Prod.ext ?_ ?_)
    · simp
    · exact AffineMap.lineMap_apply_module' ..
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : z s ∈ S :=
    (eq s).symm ▸ hc.mapsTo_lineMap ha.1 hb.1 hs
  have der (s : ℝ) : HasDerivAt z v s := by
    have w : z = fun s => s • v + e (u, a) := by
      funext r
      rw [eq, AffineMap.lineMap_apply_module', ← map_sub]
      simp [v]
    rw [w]
    simpa using ((hasDerivAt_id' s).smul_const v).add_const (e (u, a))
  let q s := profile y t (f (z s))
  let q' s := vel f 0 (z s) v - t * vel f y (z s) v
  let q'' s := acc f 0 (z s) v - t * acc f y (z s) v
  have hq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt q (q' s) s ∧ HasDerivAt q' (q'' s) s := by
    have dx y' := derivatives f y' (der s) (hf _ (hz _ hs))
    refine ⟨?_, (dx 0).2.sub ((dx y).2.const_mul t)⟩
    have d := (dx 0).1.sub ((dx y).1.const_mul t)
    simp only [sub_zero] at d
    exact d
  have cv : ConvexOn ℝ (Icc 0 1) q :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
      (fun s hs => (hq s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (hq s (interior_subset hs)).1.hasDerivWithinAt)
      (fun s hs => (hq s (interior_subset hs)).2.hasDerivWithinAt)
      (fun s hs => sub_nonneg.mpr (h _ (hz _ (interior_subset hs)) _))
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨hz _ hs, ((cv.convex_lt l).ordConnected.out (x := 0) (y := 1) ?_ ?_ hs).2⟩
  · exact ⟨by simp, by simpa [q, z] using ha.2⟩
  · exact ⟨by simp, by simpa [q, z] using hb.2⟩

public theorem patch {X : Type} [TopologicalSpace X] (g : X → G)
    (u : OpenPartialHomeomorph E X) {z : E} (hz : z ∈ u.source)
    (hf : ContDiffAt ℂ 2 (g ∘ u) z)
    (inj : Function.Injective (fderiv ℂ (g ∘ u) z))
    {i : ℤ} (hi : (finrank ℂ E : ℤ) < i)
    (A : Type) [AddCommGroup A] [Finite A] :
    ∃ p : Patch A i g, u z ∈ p.domain := by
  obtain ⟨e, S, ho, hc, hz', sub, sm, st⟩ := stable (g ∘ u) hf inj (u.open_source.mem_nhds hz)
  let T (s : Set X) := S ∩ u ⁻¹' s
  let U s := e ⁻¹' T s
  let good s := ∀ x, Convex ℝ {v | (x, v) ∈ U s}
  refine ⟨⟨u '' S, u.isOpen_image_of_subset_source ho sub, good, ?_, ?_, ?_⟩, z, hz', rfl⟩
  · intro s t hs ht x
    have h : {v | (x, v) ∈ U (s ∩ t)} = {v | (x, v) ∈ U s} ∩ {v | (x, v) ∈ U t} := by
      ext
      simp only [T, U, mem_ofPred_eq, mem_preimage, mem_inter_iff]
      tauto
    rw [h]
    exact (hs x).inter (ht x)
  · intro y
    filter_upwards [st y] with t ht l x
    exact convex_profile (g ∘ u) hc sm ht l x
  · intro s hs h j hj
    have ot : IsOpen (T s) := by
      simpa [← inter_assoc, inter_eq_self_of_subset_left sub] using ho.inter (u.isOpen_inter_preimage hs)
    have ts : T s ⊆ u.source := inter_subset_left.trans sub
    let q : U s ≃ₜ T s := e.toHomeomorph.subtype (fun _ => Iff.rfl)
    refine Spanned.homeo (u.homeomorphOfImageSubsetSource ts ?_).symm
      (Spanned.homeo q.symm (fibers (ot.preimage e.continuous) h ?_))
    · unfold T; rw [image_inter_preimage, inter_comm]
    · simpa [Model, V] using (show (finrank ℂ E : ℤ) ≤ j by omega)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse
