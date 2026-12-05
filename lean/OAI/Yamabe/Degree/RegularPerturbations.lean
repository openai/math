module

public import OAI.Yamabe.Degree.CokernelSpanning
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.Yamabe.Degree.SardSmale
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.UpperCompactness
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Gauge.Slice

namespace OAI

/-!
# Equivariant Sard

At jointly transverse parameters, apply the sliced version. Saturate the
resulting neighborhood and use upper compactness to return to the quotient.
-/

set_option autoImplicit false

noncomputable section

open Function Set Filter
open scoped Topology ContDiff

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

namespace Transversality

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [LieGroup G] [CompleteSpace X] [CompleteSpace Y] in
/-- Transfer regularity from one gauge representative. -/
private theorem regular_of_act {f : S × X → Y} {s : S} {x : X}
    (e : ∀ᶠ t in 𝓝 s, Equivariant a b (fun y => f (t, y))) (g : G)
    (d : DifferentiableAt ℝ f (s, a.act g x))
    (r : Surjective (fderiv ℝ f (s, a.act g x))) :
    DifferentiableAt ℝ f (s, x) ∧ Surjective (fderiv ℝ f (s, x)) := by
  let L := ContinuousLinearEquiv.prodCongr (.refl ℝ S) (a.lin g)
  let M := (b.lin g).symm
  let A := Prod.map (@id S) (a.act g)
  have hA : HasFDerivAt A L.toContinuousLinearMap (s, x) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      (((a.lin g).hasFDerivAt.comp (s, x) (hasFDerivAt_snd (𝕜 := ℝ))).add_const (a.shift g))
  have eq : f =ᶠ[𝓝 (s, x)] M ∘ f ∘ A := by
    filter_upwards [continuousAt_fst.eventually e] with ⟨t, y⟩ et
    change f (t, y) = (b.lin g).symm (f (t, _))
    simpa using congrArg (b.lin g).symm (et g y).symm
  change DifferentiableAt ℝ f (A (s, x)) at d
  have chain := (M.hasFDerivAt.comp _ (d.hasFDerivAt.comp _ hA)).congr_of_eventuallyEq eq
  refine ⟨chain.differentiableAt, ?_⟩
  rw [chain.fderiv]
  exact M.surjective.comp (r.comp L.surjective)

/-- Return from the sliced local regularity theorem to a theorem in an
orbit-space neighborhood. Shrink to product neighborhoods and use that,
by the slice theorem, all nearby orbits have representatives on the chosen
slice. Equivariance near the given parameter and extra-variable values can
then transfer regularity. -/
private theorem local_param [FiniteDimensional ℝ S] (ha : a.Regular)
    {F : P → S × X → Y} {p₀ : P} {s : S} {x : X}
    (zero : F p₀ (s, x) = 0) (free : a.Free x)
    (equiv : ∀ᶠ w in 𝓝 (p₀, s), Equivariant a b (fun y => F w.1 (w.2, y)))
    (sm : ∀ᶠ w in 𝓝 (p₀, s, x), ContDiffAt ℝ ∞ (uncurry F) w)
    (fred : (linearization a (fun y => F p₀ (s, y)) x).IsFredholm)
    (surj : Surjective (fderiv ℝ (uncurry F) (p₀, s, x))) :
    ∃ V ∈ 𝓝 (s, a.orbitProjection x), ∀ᶠ p in 𝓝 p₀ ⊓ residual P,
      ∀ z, (z.1, a.orbitProjection z.2) ∈ V → F p z = 0 →
        DifferentiableAt ℝ (F p) z ∧ Surjective (fderiv ℝ (F p) z) := by
  obtain ⟨B, sl⟩ := ha.has_slice free
  obtain ⟨sl⟩ := sl
  have left : (linearization a (fun y => F p₀ (s, y)) x).IsLeftInverse B :=
    fun u => DFunLike.congr_fun sl.left u
  obtain ⟨U, hU, reg⟩ := sliced sm surj (a.velocity x) B left
    (fun u => DFunLike.congr_fun (equiv.self_of_nhds.derivative_comp_velocity zero) u)
    (fred.augmentation_fredholm left.adm).ker_finiteDimensional
  obtain ⟨A, hA, D, hD, sub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨E, hE, T, hT, sub'⟩ := mem_nhds_prod_iff.mp hD
  obtain ⟨A', hA', E', hE', heq⟩ := mem_nhds_prod_iff.mp equiv.eventually_nhds
  let W := a.orbitProjection '' {y | y ∈ T ∧ B (y - x) = 0}
  have hW : W ∈ 𝓝 (a.orbitProjection x) := by
    apply mem_of_superset (a.isOpenMap_q.image_mem_nhds
      (ha.eventually_slice free sl.left hT))
    rintro _ ⟨y, ⟨g, hg⟩, rfl⟩
    exact ⟨_, hg, a.q_act g y⟩
  refine ⟨_, prod_mem_nhds (inter_mem hE hE') hW, ?_⟩
  filter_upwards [reg.filter_mono inf_le_right, mem_inf_of_left hA,
    mem_inf_of_left hA'] with p hp hpA hpA'
  rintro ⟨t, y⟩ ⟨⟨ht, ht'⟩, z, hz, he⟩ hzero
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp he.symm
  have h : ∀ᶠ t' in 𝓝 t, Equivariant a b (fun y => F p (t', y)) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      (heq (show (p, t) ∈ _ from ⟨hpA', ht'⟩))
  obtain ⟨d, r⟩ := hp (t, a.act g y) (sub ⟨hpA, sub' ⟨ht, hz.1⟩⟩)
    (by simpa [hzero] using h.self_of_nhds g y) hz.2
  exact regular_of_act h g d r

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Upper compactness local-to-global principle. Near each orbit we have a
property for `L`-eventually all parameters. A priori the good set of parameters
depends on the orbit; we use finitely many neighborhoods. -/
private theorem around_upper {Z W : Type} [TopologicalSpace W]
    {p₀ : P} {K : P → Set Z} {q : Z → W} {L : Filter P}
    (upper : UpperCompact (fun p => q '' K p) p₀) (lim : L ≤ 𝓝 p₀)
    {R : P → Z → Prop}
    (loc : ∀ z ∈ K p₀, ∃ U ∈ 𝓝 (q z), ∀ᶠ p in L, ∀ y ∈ K p, q y ∈ U → R p y) :
    ∀ᶠ p in L, ∀ y ∈ K p, R p y := by
  let H (S : Set W) := ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ᶠ p in L, ∀ y ∈ K p, q y ∈ U → R p y
  have cover : H (q '' K p₀) := by
    refine upper.1.induction_on (p := H) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl, by simp⟩
    · rintro s t h ⟨U, o, sub, hU⟩
      exact ⟨U, o, h.trans sub, hU⟩
    · rintro s t ⟨U, o, sub, hU⟩ ⟨V, o', sub', hV⟩
      refine ⟨_, o.union o', union_subset_union sub sub', ?_⟩
      filter_upwards [hU, hV] with p hp hp' y hy hq using Or.elim hq (hp y hy) (hp' y hy)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨U, hu, hU⟩ := loc z hz
      obtain ⟨V, sub, o, hv⟩ := mem_nhds_iff.mp hu
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (o.mem_nhds hv), V, o, Subset.rfl,
        hU.mono fun _ hp y hy hq => hp y hy (sub hq)⟩
  obtain ⟨U, o, sub, hU⟩ := cover
  filter_upwards [hU, (upper.2 U o sub).filter_mono lim]
    with p hp sub' y hy using hp y hy (sub' ⟨y, hy, rfl⟩)

/-- Extra unknowns `S`, e.g. time, are acted on trivially. -/
public theorem transverse_param {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S]
    (ha : a.Regular)
    {F : P → S × X → Y} {K : P → Set (S × X)} {p₀ : P}
    (upper : UpperCompact (fun p => Prod.map id a.orbitProjection '' K p) p₀)
    (zero : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K p, F p z = 0)
    (free : ∀ z ∈ K p₀, a.Free z.2)
    (equiv : ∀ z ∈ K p₀, ∀ᶠ w in 𝓝 (p₀, z.1), Equivariant a b (fun y => F w.1 (w.2, y)))
    (sm : ∀ z ∈ K p₀, ∀ᶠ w in 𝓝 (p₀, z), ContDiffAt ℝ ∞ (uncurry F) w)
    (fred : ∀ z ∈ K p₀, (linearization a (fun y => F p₀ (z.1, y)) z.2).IsFredholm)
    (surj : ∀ z ∈ K p₀, Surjective (fderiv ℝ (uncurry F) (p₀, z))) :
    ∀ᶠ p in 𝓝 p₀ ⊓ residual P, RegularZero (F p) (K p) := by
  apply around_upper upper inf_le_left
  rintro ⟨s, x⟩ hz
  obtain ⟨U, u, hu⟩ := local_param ha (zero.self_of_nhds _ hz) (free _ hz) (equiv _ hz)
    (sm _ hz) (fred _ hz) (surj _ hz)
  refine ⟨U, u, ?_⟩
  filter_upwards [hu, zero.filter_mono inf_le_left] with p hp h0 z hz he
  exact (hp z he (h0 z hz)).2

public theorem transverse (ha : a.Regular)
    {F : P → X → Y} {K : P → Set X} {p₀ : P}
    (upper : UpperCompact (fun p => a.orbitProjection '' K p) p₀)
    (zero : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K p, F p x = 0)
    (free : ∀ x ∈ K p₀, a.Free x)
    (equiv : ∀ᶠ p in 𝓝 p₀, Equivariant a b (F p))
    (sm : ∀ x ∈ K p₀, ∀ᶠ z in 𝓝 (p₀, x), ContDiffAt ℝ ∞ (uncurry F) z)
    (fred : ∀ x ∈ K p₀, (linearization a (F p₀) x).IsFredholm)
    (surj : ∀ x ∈ K p₀, Surjective (fderiv ℝ (uncurry F) (p₀, x))) :
    ∀ᶠ p in 𝓝 p₀ ⊓ residual P, RegularZero (F p) (K p) := by
  -- Add a dummy real unknown and apply the more general theorem.
  let I p := Prod.mk (0 : ℝ) '' K p
  have mem p : ∀ z ∈ I p, z.2 ∈ K p := by rintro _ ⟨x, hx, rfl⟩; exact hx
  let T p : ℝ × X → Y := fun z => F p z.2
  let π : P × ℝ × X →L[ℝ] P × X :=
    (ContinuousLinearMap.fst ℝ P _).prod
      ((ContinuousLinearMap.snd ℝ ℝ X).comp (.snd ℝ P _))
  have h : ∀ᶠ p in 𝓝 p₀ ⊓ residual P, RegularZero (T p) (I p) := by
    refine transverse_param (b := b) ha ?_ ?_ (fun z hz => free _ (mem _ z hz))
      ?_ ?_ (fun z hz => fred _ (mem _ z hz)) ?_
    · simpa [I, ← image_comp] using upper.image (f := fun _ => Prod.mk (0 : ℝ))
        (fun _ _ => continuousAt_const.prodMk_nhds continuousAt_snd)
    · exact zero.mono fun p hp z hz => hp _ (mem p z hz)
    · exact fun z _ => (continuous_fst.tendsto (p₀, z.1)).eventually equiv
    · intro z hz
      filter_upwards [(π.continuous.tendsto (p₀, z)).eventually (sm _ (mem _ z hz))]
        with w hw using hw.comp w π.contDiff.contDiffAt
    · intro z hz
      have d : DifferentiableAt ℝ (uncurry F) (π (p₀, z)) :=
        (sm _ (mem _ z hz)).self_of_nhds.differentiableAt (by simp)
      change Surjective (fderiv ℝ (uncurry F ∘ π) _)
      rw [(d.hasFDerivAt.comp _ π.hasFDerivAt).fderiv]
      exact (surj _ (mem _ z hz)).comp (show Surjective π from fun (p, x) => ⟨(p, 0, x), rfl⟩)
  filter_upwards [h] with p hp x hx y
  obtain ⟨w, rfl⟩ := hp (0, x) ⟨x, hx, rfl⟩ y
  by_cases d : DifferentiableAt ℝ (T p) (0, x)
  · have d' : DifferentiableAt ℝ (F p) x :=
      d.comp x ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
    exact ⟨w.2, DFunLike.congr_fun
      (d'.hasFDerivAt.comp ((0 : ℝ), x) (f := Prod.snd) hasFDerivAt_snd).fderiv.symm w⟩
  · exact ⟨0, by rw [map_zero, fderiv_zero_of_not_differentiableAt d]; rfl⟩

public theorem residual_neBot (p : P) : (𝓝 p ⊓ residual P).NeBot := by
  have := FiniteDimensional.complete ℝ P
  exact inf_neBot_iff.mpr fun _ hs _ ht =>
    mem_closure_iff_nhds.mp (dense_of_mem_residual ht p) _ hs

end Transversality

public theorem family_transverse
    {F : P → X → Y} {K : P → Set X} {o : ∀ p, OrientationField a (F p)} {p₀ : P}
    (fam : ∀ᶠ p in 𝓝 p₀, OrientedFamilyAt a b F K o p)
    (sm : ∀ x ∈ K p₀, ∀ᶠ z in 𝓝 (p₀, x), ContDiffAt ℝ ∞ (uncurry F) z)
    (surj : ∀ x ∈ K p₀, Surjective (fderiv ℝ (uncurry F) (p₀, x))) :
    ∀ᶠ p in 𝓝 p₀ ⊓ residual P, RegularZero (F p) (K p) := by
  have h := fam.self_of_nhds
  exact Transversality.transverse h.aGood h.upper (fam.mono fun _ hp => hp.zero) h.free
    (fam.mono fun _ hp => hp.equiv) sm (fun _ hx => (h.soundAt hx).fredholm) surj

end Yamabe.Degree

end

end OAI
