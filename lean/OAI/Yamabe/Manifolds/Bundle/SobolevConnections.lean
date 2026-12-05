module

public import OAI.Yamabe.Manifolds.Bundle.MixedConnections
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Manifolds.Bundle.FamilyCurvature
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Lie.Tangent
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Alternating.Wedge
import OAI.Yamabe.Sobolev.MixedAlgebra
import OAI.Yamabe.Sobolev.MixedComposition
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.MixedDerivatives

namespace OAI

/-!
# Mixed Sobolev regularity of connections
-/

public section
namespace Yamabe.Manifolds.Bundle
open OAI.Yamabe.Sobolev Set Filter Topology

sobModels X E
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ (Lie G)]
variable {T T' : Type} [TopologicalSpace T] [Space T] [TopologicalSpace T'] [Space T']
variable {s : Set T} {p : T} {x : X}
variable {n : ℕ∞} {m : ℕ} [HighOrder m]
variable {P : Bundle X G} {A A' : T → Connection X G}

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ (Lie G)] [HighOrder m] in
private theorem mixedConnectionWithin_iff :
    P.MixedConnectionWithin n m A s p x ↔ MixedRegularityWithin n m (fun t => P.connectionCoefficient x (A t) univ) s p x :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ (Lie G)] [HighOrder m] in
private theorem MixedConnectionWithin.coefficient_regular (h : P.MixedConnectionWithin n m A s p x) :
    MixedRegularityWithin n m (fun t => P.connectionCoefficient x (A t) univ) s p x :=
  mixedConnectionWithin_iff.mp h

/-! ### Comparison with ordinary regularity and basic operations -/

omit [FiniteDimensional ℝ (Lie G)] in
theorem ConnectionFamilyAt.mixedConnection (h : P.ConnectionFamilyAt ⊤ A p x) :
    P.MixedConnection n m A p x :=
  mixedConnectionWithin_iff.mpr <| MixedRegularity.of_joint (h.coeff.of_le le_top)

omit [FiniteDimensional ℝ (Lie G)] [HighOrder m] in
theorem MixedConnection.connectionFamilyAt (h : P.MixedConnection n m A p x)
    (i : ℕ) (hin : (i : ℕ∞) ≤ n) (him : i + 3 ≤ m) :
    P.ConnectionFamilyAt i A p x :=
  connectionFamilyWithin_iff_connectionCoefficient.mpr <| MixedRegularity.joint h.coefficient_regular hin him

omit [FiniteDimensional ℝ (Lie G)] in
theorem SmoothConnection.cSob {a : Connection X G} (h : P.SmoothConnection ⊤ a) :
    P.SobolevConnection m a :=
  fun x => ConnectionFamilyAt.mixedConnection (SmoothConnectionWithin.connectionFamilyWithin (h x))

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ (Lie G)] [HighOrder m] in
theorem MixedConnectionWithin.of_le {n' : ℕ∞} {m' : ℕ} [HighOrder m']
    (h : P.MixedConnectionWithin n m A s p x) (hn : n' ≤ n) (hm : m' ≤ m) :
    P.MixedConnectionWithin n' m' A s p x :=
  mixedConnectionWithin_iff.mpr <| (h.coefficient_regular.of_le hn).lower hm

omit [FiniteDimensional ℝ (Lie G)] [HighOrder m] [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem MixedConnectionWithin.mono {s' : Set T} (h : P.MixedConnectionWithin n m A s p x)
    (hs : s' ⊆ s) :
    P.MixedConnectionWithin n m A s' p x :=
  mixedConnectionWithin_iff.mpr <| h.coefficient_regular.mono hs

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ (Lie G)] [HighOrder m] in
theorem MixedConnectionWithin.congr (h : P.MixedConnectionWithin n m A s p x)
    (he : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p,x), A' z.1 z.2 = A z.1 z.2) :
    P.MixedConnectionWithin n m A' s p x :=
  mixedConnectionWithin_iff.mpr <| h.coefficient_regular.congr <| he.mono fun _ hz => connectionCoefficient_congr hz

omit [FiniteDimensional ℝ (Lie G)] [HighOrder m] [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem MixedConnectionWithin.reparam {f : T' → T} {q : T'} {t : Set T'}
    (h : P.MixedConnectionWithin n m A s (f q) x) (hf : SmoothWithin n f t q)
    (hm : MapsTo f t s) :
    P.MixedConnectionWithin n m (fun y => A (f y)) t q x :=
  mixedConnectionWithin_iff.mpr <| h.coefficient_regular.reparamW hf (eventually_nhdsWithin_of_forall hm)

omit [FiniteDimensional ℝ (Lie G)] [HighOrder m] [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem MixedConnection.reparam {f : T' → T} {q : T'}
    (h : P.MixedConnection n m A (f q) x) (hf : SmoothAt n f q) :
    P.MixedConnection n m (fun y => A (f y)) q x :=
  MixedConnectionWithin.reparam h hf fun _ _ => trivial

omit [FiniteDimensional ℝ (Lie G)] in
theorem MixedConnectionWithin.smoothConnectionAt (h : P.MixedConnectionWithin n m A s p x) :
    P.SmoothConnectionAt 2 (A p) x :=
  smoothConnectionWithin_iff_connectionCoefficient.mpr <| h.coefficient_regular.right (r := 2) (le_trans (by decide) (high_order m))

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X
    ⊤] in
theorem MixedConnectionWithin.slice (h : P.MixedConnectionWithin n m A s p x) :
    P.MixedConnection ⊤ m (fun _ : ℝ => A p) 0 x :=
  mixedConnectionWithin_iff.mpr h.coefficient_regular.slice

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X
    ⊤] in
theorem SobolevConnection.mixedConnectionWithin {a : Connection X G}
    (h : P.SobolevConnection m a) :
    P.MixedConnectionWithin n m (fun _ => a) s p x :=
  mixedConnectionWithin_iff.mpr (h x).coefficient_regular.slice

omit [FiniteDimensional ℝ (Lie G)] in
theorem MixedConnectionWithin.sub (h : P.MixedConnectionWithin n m A s p x)
    (h' : P.MixedConnectionWithin n m A' s p x) :
    ((tangentBundle X).hom P.ad).MixedSectionWithin n m (fun t => A t - A' t) s p x := by
  unfold MixedSectionWithin
  refine (h.coefficient_regular.sub h'.coefficient_regular).congr (Eventually.of_forall fun z => ?_)
  symm
  exact connectionCoefficient_sub_connectionCoefficient

omit [FiniteDimensional ℝ (Lie G)] in
theorem MixedConnectionWithin.add (h : P.MixedConnectionWithin n m A s p x)
    (h' : ((tangentBundle X).hom P.ad).MixedSectionWithin n m A' s p x) :
    P.MixedConnectionWithin n m (fun t => A t + A' t) s p x :=
  mixedConnectionWithin_iff.mpr <| (h.coefficient_regular.add h'.localFrame).congr (Eventually.of_forall fun _ => connectionCoefficient_add)

/-! ### Potential in a fixed frame and locality -/

private theorem spatial
    {X T : Type} [TopologicalSpace X] [TopologicalSpace T] (s : Set T) (p : T) (x : X) :
    Tendsto Prod.snd (𝓝[insert p s ×ˢ univ] (p,x)) (𝓝 x) :=
  continuous_snd.continuousAt.continuousWithinAt

private theorem spatialWithin
    {X T : Type} [TopologicalSpace X] [TopologicalSpace T] (s : Set T) (p : T) (x : X) :
    Tendsto Prod.snd (𝓝[insert p s ×ˢ univ] (p,x)) (𝓝[univ] x) := by
  rw [nhdsWithin_univ]
  exact spatial s p x

omit [FiniteDimensional ℝ (Lie G)] in
private theorem changePotential
    (hP : P.RegularAt ⊤ x) {u v : X → G} (hu : P.SmoothFrameAt ⊤ u x) (hv : P.SmoothFrameAt ⊤ v x)
    (h : ((tangentBundle X).hom 1).MixedSectionWithin n m (fun t => P.potential u (A t)) s p x) :
    ((tangentBundle X).hom 1).MixedSectionWithin n m (fun t => P.potential v (A t)) s p x := by
  let g := v⁻¹ * u
  have hg : SmoothWithin ⊤ g univ x := hv.inv_mul hu
  have hAd : ((1 : VectorBundle X (Lie G)).hom 1).MixedSectionWithin n m
      (fun _ y => (Lie.Ad G (g y)).toContinuousLinearMap) s p x :=
    MixedRegularityWithin.space (((Lie.Ad G).smooth.comp_smoothWithin hg).cle_coe.of_le le_top)
  have hd : ((tangentBundle X).hom 1).SmoothSectionAt ⊤ (Lie.logDerivativeWithin g⁻¹ univ) x :=
    (hg.ginv.of_le le_top).logDerivativeWithin trivial uniqueDiffOnLeaves_univ
  refine ((hAd.clm_comp h).add (MixedSectionWithin.space (hd.of_le le_top))).congr ?_
  have ht := spatial s p x
  filter_upwards [ht.eventually hP.eventually, ht.eventually (hu.eventually hP),
      ht.eventually (hv.eventually hP)] with z hP hu hv
  rw [potential, potentialWithin_change (mem_univ z.2) uniqueDiffOnLeaves_univ (hP.of_le le_top) (hu.of_le le_top) (hv.of_le le_top),
    one_gaugeWithin]

omit [FiniteDimensional ℝ (Lie G)] in
theorem MixedConnectionWithin.potential (h : P.MixedConnectionWithin n m A s p x)
    (hP : P.RegularAt ⊤ x) {g : X → G} (hg : P.SmoothFrameAt ⊤ g x) :
    ((tangentBundle X).hom 1).MixedSectionWithin n m (fun t => P.potential g (A t)) s p x :=
  changePotential hP smoothFrameWithin_frame hg h

omit [FiniteDimensional ℝ (Lie G)] in
theorem MixedConnectionWithin.eventually (h : P.MixedConnectionWithin n m A s p x)
    (hP : P.RegularAt ⊤ x) :
    ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p,x), P.MixedConnectionWithin n m A s z.1 z.2 := by
  unfold MixedConnectionWithin at h
  have ht := spatial s p x
  filter_upwards [ht.eventually hP.eventually, ht.eventually hP.eventually_frame,
      h.eventually (((regular_tangentBundle X).regularAt).hom regularAt_one)] with z hP hf h
  exact changePotential hP hf smoothFrameWithin_frame h

/-! ### Functoriality -/

section
sobModels Y F

omit [FiniteDimensional ℝ (Lie G)] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    in
theorem MixedConnectionWithin.pull {y : Y} {f : Y → X}
    (h : P.MixedConnectionWithin n m A s p (f y)) (hP : P.RegularAt ⊤ (f y))
    (hf : SmoothAt ⊤ f y) (hd : Function.Surjective (diff f y)) :
    (P.pull f).MixedConnectionWithin n m (fun t => Connection.pull f (A t)) s p y := by
  refine mixedConnectionWithin_iff.mpr ?_
  have hc := h.coefficient_regular.pull hf hd
  have hdf := hf.smoothSectionWithin_diffWithin (m := ⊤) le_top trivial uniqueDiffOnLeaves_univ
  unfold SmoothSectionWithin at hdf
  refine (hc.clm_comp (MixedRegularityWithin.space (hdf.of_le le_top))).congr ?_
  filter_upwards [(spatialWithin s p y).eventually (connectionCoefficient_pullWithin uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf.of_le le_top)
      (Eventually.of_forall fun _ => trivial) (hP.of_le le_top))] with z hz using hz _

end

variable {H : Type} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [FiniteDimensional ℝ (Lie H)]

omit [FiniteDimensional ℝ (Lie H)] [FiniteDimensional ℝ (Lie G)] in
theorem MixedConnectionWithin.push (h : P.MixedConnectionWithin n m A s p x)
    (hP : P.RegularAt ⊤ x) (ρ : G →G H) :
    (P.push ρ).MixedConnectionWithin n m (fun t => Connection.push ρ (A t)) s p x := by
  refine mixedConnectionWithin_iff.mpr ?_
  refine ((MixedRegularityWithin.const (y := ρ.dLie)).clm_comp h.coefficient_regular).congr ?_
  filter_upwards [(spatialWithin s p x).eventually (connectionCoefficient_push ρ uniqueDiffOnLeaves_univ (hP.of_le le_top))]
    with z hz using hz _

omit [FiniteDimensional ℝ (Lie G)] [FiniteDimensional ℝ (Lie H)] in
theorem MixedConnectionWithin.of_push₂
    {J : Type} [Group J] [TopologicalSpace J] [Space J] [LieGroup J] [FiniteDimensional ℝ (Lie J)]
    (hP : P.RegularAt ⊤ x) (ρ : G →G H) (σ : G →G J)
    (l : Lie H × Lie J →L[ℝ] Lie G)
    (hl : ∀ v, l (ρ.dLie v, σ.dLie v) = v)
    (h₁ : (P.push ρ).MixedConnectionWithin n m (fun t => Connection.push ρ (A t)) s p x)
    (h₂ : (P.push σ).MixedConnectionWithin n m (fun t => Connection.push σ (A t)) s p x) :
    P.MixedConnectionWithin n m A s p x := by
  refine mixedConnectionWithin_iff.mpr ?_
  refine ((MixedRegularityWithin.const (y := l)).clm_comp (h₁.coefficient_regular.clm_prod h₂.coefficient_regular)).congr ?_
  have ht := spatialWithin s p x
  filter_upwards [ht.eventually (connectionCoefficient_push ρ uniqueDiffOnLeaves_univ (hP.of_le le_top)),
      ht.eventually (connectionCoefficient_push σ uniqueDiffOnLeaves_univ (hP.of_le le_top))] with z h₁ h₂
  rw [h₁, h₂]
  apply ContinuousLinearMap.ext
  exact fun _ => (hl _).symm

/-! ### Curvature -/

open ContinuousAlternatingMap

theorem MixedConnectionWithin.curvature (h : P.MixedConnectionWithin n (m+1) A s p x)
    (hP : P.RegularAt ⊤ x) :
    (P.ad.forms 2).MixedSectionWithin n m (fun t => P.curvature (A t)) s p x := by
  let α := fun t y => Alternating.of1 (P.connectionCoefficient x (A t) univ y)
  have hα : MixedRegularityWithin n (m+1) α s p x :=
    h.coefficient_regular.clm Alternating.equiv1.toLinearIsometry.toContinuousLinearMap
  have : FiniteDimensional ℝ (Alternating E (Lie G) 1) :=
    Alternating.equiv1.toLinearEquiv.finiteDimensional
  have hd := hα.dx_fr.clm (alternatizeUncurryFinCLM ℝ E (Lie G))
  have hq := ((hα.clm (Alternating.wedgeL (Lie.ad G))).clm_apply hα).const_smul (2⁻¹ : ℝ)
  unfold MixedSectionWithin
  refine (hd.add (hq.lower (Nat.le_succ m))).congr ?_
  have ht := spatial s p x
  have hc : ∀ᶠ y in 𝓝 x, y ∈ chartSource x :=
    chartSource_mem x
  filter_upwards [ht.eventually hc, ht.eventually hP.eventually, ht.eventually hP.eventually_frame,
      h.eventually hP, hα.eventually] with z hc hP hf h hα
  exact curvatureWithin_connectionCoefficient (mem_univ z.2) uniqueDiffOnLeaves_univ hc (hP.of_le le_top) (hf.of_le le_top)
    (h.smoothConnectionAt.of_le (by decide)) (hα.right (r := 1) (le_trans (by decide) (high_order (m+1))))

/-! ### Operations on vector bundles -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {Q : VectorBundle X V} {Q' : VectorBundle X W} {B : T → VectorConnection X V} {B' : T → VectorConnection X W}

theorem MixedConnectionWithin.covariantDerivative (h : Q.MixedConnectionWithin n m B s p x)
    (hQ : Q.RegularAt ⊤ x)
    {u : T → X → V} (hu : Q.MixedSectionWithin n (m+1) u s p x) :
    ((tangentBundle X).hom Q).MixedSectionWithin n m (fun t => Q.covariantDerivative (B t) (u t)) s p x := by
  unfold MixedSectionWithin
  refine (hu.localFrame.dx_fr.add
      (h.coefficient_regular.clm_flip.clm_apply (hu.localFrame.lower (Nat.le_succ m)))).congr ?_
  have ht := spatial s p x
  filter_upwards [ht.eventually hQ.eventually, ht.eventually hQ.eventually_frame,
      hu.eventually (hQ.of_le le_top)] with z hQ hf hu
  exact covariantDerivativeWithin_connectionCoefficient (mem_univ z.2) uniqueDiffOnLeaves_univ hQ.self (hf.of_le le_top) _
    (hu.right (r := 1) (le_trans (by decide) (high_order (m+1))))

theorem MixedConnectionWithin.hom (h : Q.MixedConnectionWithin n m B s p x)
    (h' : Q'.MixedConnectionWithin n m B' s p x)
    (hQ : Q.RegularAt ⊤ x) (hQ' : Q'.RegularAt ⊤ x) :
    (Q.hom Q').MixedConnectionWithin n m (fun t => VectorConnection.hom (B t) (B' t)) s p x := by
  refine mixedConnectionWithin_iff.mpr ?_
  refine (((MixedRegularityWithin.const (y := ContinuousLinearMap.compL ℝ V W W)).clm_comp h'.coefficient_regular).sub
      ((MixedRegularityWithin.const (y := (ContinuousLinearMap.compL ℝ V V W).flip)).clm_comp h.coefficient_regular))
    |>.congr ?_
  filter_upwards [(spatialWithin s p x).eventually
      (connectionCoefficient_hom uniqueDiffOnLeaves_univ (hQ.of_le le_top) (hQ'.of_le le_top))]
    with z hz using hz _ _

end Yamabe.Manifolds.Bundle

end
end OAI
