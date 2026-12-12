module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Topology.Homotopy.Lifting
import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.ZeroDifferential
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.Manifolds.LocalContractions

/-!
# Exactness of closed one-forms

A closed Banach-valued one-form on a simply connected manifold has a global primitive. Local
primitives on convex coordinate sets differ by locally constant functions.
-/

namespace OAI

namespace Yamabe.Manifolds

open Filter Set Topology

/-- Local primitives differing by locally constant functions glue after adjustment
by locally constant functions. Use the associated covering (fiber a torsor for
the discrete group V). -/
private lemma glue_primitives {X V : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [AddCommGroup V]
    (U : X → Set X) (hop : ∀ i, IsOpen (U i)) (hm : ∀ i, i ∈ U i)
    (f : X → X → V)
    (hd : ∀ i j, ∀ x ∈ U i ∩ U j,
      ∀ᶠ y in 𝓝 x, f i y - f j y = f i x - f j x) :
    ∃ g : X → V, ∀ i, ∃ c, g =ᶠ[𝓝 i] fun x => f i x + c := by
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  let B : FiberBundleCore X X V :=
    { baseSet := U
      isOpen_baseSet := hop
      indexAt := id
      mem_baseSet_at := hm
      coordChange := fun i j x v => (f i x - f j x) + v
      coordChange_self := by simp
      coordChange_comp := by intros; abel
      continuousOn_coordChange := by
        rintro i j ⟨x, v⟩ ⟨hx, -⟩
        have h₁ : ContinuousAt (fun x => f i x - f j x) x :=
          continuousAt_const.congr ((hd i j x hx).mono fun _ h => h.symm)
        exact ((h₁.comp (x := (x, v)) continuousAt_fst).add continuousAt_snd).continuousWithinAt }
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hc : IsCoveringMap B.proj := FiberBundle.isCoveringMap
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    hc.existsUnique_continuousMap_lifts (.id _) x₀ ⟨x₀, (0 : V)⟩ rfl
  -- Thus s gives the locally constant shifts to use. Write v(x) for
  -- the shift of f x near x, i.e., the value of s at x in chart x.
  have hs' (x) : (s x).1 = x := congrFun hs x
  let v : X → V := fun x => (s x).2
  refine ⟨fun x => f x x + v x, fun i => ?_⟩
  let c := fun x => (B.localTriv i (s x)).2
  have h : ContinuousAt c i := by
    have hm' : s i ∈ (B.localTriv i).source := by
      change (s i).1 ∈ U i
      rw [hs']
      exact hm i
    exact (((B.localTriv i).toOpenPartialHomeomorph.continuousAt hm').comp
      s.continuous.continuousAt).snd
  refine ⟨c i, ?_⟩
  filter_upwards [h (isOpen_discrete {c i} |>.mem_nhds rfl)] with x (hx : c x = c i)
  rw [← hx]
  change f x x + v x = f i x + ((f (s x).1 (s x).1 - f i (s x).1) + v x)
  rw [hs']
  abel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private lemma convex_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U) (α : Form E V 1)
    (ha : ∀ x ∈ U, SmoothAt 1 α x)
    (hcl : ∀ x ∈ U, exteriorDerivative α x = 0) :
    ∃ f : E → V, ∀ x ∈ U, SmoothAt 1 f x ∧ diff f x = Alternating.to1 (α x) := by
  -- Translate from 1-forms and their exterior derivative to CLMs
  -- and symmetry of the total derivative.
  let L : Alternating E V 1 →L[ℝ] E →L[ℝ] V := Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let a := L ∘ α
  have ha' (x) (hx : x ∈ U) :
      HasFDerivAt a (L ∘L fderiv ℝ α x) x :=
    L.hasFDerivAt.comp _ ((ha x hx).contDiffAt.differentiableAt (by decide)).hasFDerivAt
  have he : ∀ x ∈ U, ∀ v w, fderiv ℝ a x v w = fderiv ℝ a x w v := by
    intro x hx v w
    have h := DFunLike.congr_fun (hcl x hx) ![v, w]
    rw [exteriorDerivative_normed, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two, Alternating.apply_eq_to1, Alternating.apply_eq_to1] at h
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at h
    rw [(ha' x hx).fderiv]
    exact sub_eq_zero.mp ((sub_eq_add_neg _ _).trans h)
  obtain ⟨f, hf⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun x hx => (ha' x hx).differentiableAt.differentiableWithinAt) he
  have hs : ContDiffOn ℝ 1 f U := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen ho, contDiffOn_zero]
    refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
      by simp, ContinuousOn.congr (f := a) ?_ (fun x hx => (hf x hx).fderiv)⟩
    exact fun x hx => (ha' x hx).continuousAt.continuousWithinAt
  exact ⟨f, fun x hx => ⟨.of_contDiffOn hs (ho.mem_nhds hx),
    by rw [diff_selfModel]; exact (hf x hx).fderiv⟩⟩

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Unparameterized X] [RegularModel X 2]
variable [Boundaryless X]
include E

private lemma local_primitive (α : Form X V 1) (ha : (Bundle.forms 1 1).SmoothSection 1 α)
    (hcl : exteriorDerivative α = 0) (x : X) :
    ∃ U : Set X, ∃ f : X → V, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, SmoothAt 1 f y ∧ diff f y = Alternating.to1 (α y) := by
  let i := inverseCoord x
  let e := coord x
  have he : SmoothAt 1 e x := smoothAt_coord_self _
  have hi : SmoothAt 2 i (e x) := (smoothOn_inverseCoord x).smoothAt (Boundaryless.inside x)
  obtain ⟨r, hr, hU⟩ := Metric.eventually_nhds_iff.mp hi.eventually
  let β := pullForm i α
  have hb (z : E) (hz : z ∈ Metric.ball (e x) r) : SmoothAt 1 β z := by
    apply Bundle.smoothSectionWithin_forms_normed.mp
    have : RegularModel X (1 + 1) := inferInstanceAs (RegularModel X 2)
    exact (ha _).pullFormWithin (mem_univ z) uniqueDiffOnLeaves_univ (hU hz)
  have hc (z : E) (hz : z ∈ Metric.ball (e x) r) : exteriorDerivative β z = 0 := by
    unfold β
    rw [exteriorDerivative_pullForm (ha _) (hU hz), pullForm, pullFormWithin_def, hcl]
    rfl
  obtain ⟨f, hf⟩ := convex_primitive Metric.isOpen_ball (convex_ball ..) β hb hc
  -- Transfer the primitive back using e.
  have hli : i ∘ e =ᶠ[𝓝 x] id :=
    mem_of_superset (chartSource_mem x) fun _ => inverseCoord_coord_plain
  have hs : ∀ᶠ y in 𝓝 x, SmoothAt 1 (f ∘ e) y ∧ diff (f ∘ e) y = Alternating.to1 (α y) := by
    filter_upwards [he.continuousAt (Metric.ball_mem_nhds _ hr), he.eventually,
      hli.eventuallyEq_nhds]
      with y hy hey hi
    have hid : diff i (e y) ∘L diff e y = .id ℝ E := by
      rw [← diff_comp ((hU hy).of_le (by decide)) hey, diff_congr hi, diff_id]
    obtain ⟨h, hd⟩ := hf _ hy
    refine ⟨h.comp hey, ?_⟩
    rw [diff_comp h hey, hd]
    ext v
    change Alternating.to1 (α (i (e y))) ((diff i (e y) ∘L diff e y) v) = _
    rw [hid, show i (e y) = y from hi.self_of_nhds]
    rfl
  obtain ⟨U, hsub, ho, hx⟩ := mem_nhds_iff.mp hs
  exact ⟨U, f ∘ e, ho, hx, fun _ h => hsub h⟩

/-- A closed 1-form on a simply connected manifold has a primitive. -/
public theorem exists_primitive [SimplyConnectedSpace X] (α : Form X V 1)
    (ha : (Bundle.forms 1 1).SmoothSection 1 α) (hcl : exteriorDerivative α = 0) :
    ∃ f : X → V, Smooth 1 f ∧ ∀ x, diff f x = Alternating.to1 (α x) := by
  have := HasBoundaryCharts.stronglyLocallyContractibleSpace X 1
  choose U f hopen hmem hf using local_primitive α ha hcl
  obtain ⟨g, hg⟩ := glue_primitives U hopen hmem f (by
    -- On overlaps the primitives have locally constant difference
    -- since the derivative of the difference is zero.
    intro i j x hx
    obtain ⟨s, ⟨ho, hxs, hc⟩, hsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
        (((hopen i).inter (hopen j)).mem_nhds hx)
    have hs : SmoothOn 1 (fun y => f i y - f j y) s := fun y hy =>
      ((hf i y (hsub hy).1).1.sub (hf j y (hsub hy).2).1).smoothWithin
    filter_upwards [ho.mem_nhds hxs] with y hy
    refine hs.is_const_of_diffWithin_eq_zero ho hc.2 ?_ hy hxs
    intro z hz
    obtain ⟨hi, hi'⟩ := hf i z (hsub hz).1
    obtain ⟨hj, hj'⟩ := hf j z (hsub hz).2
    rw [diffWithin_of_mem _ (ho.mem_nhds hz), diff]
    ext v
    rw [diffWithin_sub_apply (mem_univ z) uniqueDiffOnLeaves_univ hi hj, ← diff, ← diff, hi', hj', sub_self]
    rfl)
  refine ⟨g, fun x => ?_, fun x => ?_⟩
  · obtain ⟨c, hc⟩ := hg x
    exact ((hf x x (hmem x)).1.add smoothAt_const).congr_of_eventuallyEq hc
  · obtain ⟨c, hc⟩ := hg x
    rw [diff_congr hc, ← (hf x x (hmem x)).2]
    ext v
    exact diffWithin_add_const_apply c v

end Yamabe.Manifolds

end OAI
