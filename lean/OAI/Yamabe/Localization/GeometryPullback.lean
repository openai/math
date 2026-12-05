module

public import OAI.Yamabe.Localization.CutoffProperties
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Fredholm.LinearSign

namespace OAI

/-! Transfer geometry by pullback. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
venues Y F
venues Z G
variable {a a' : HybridGeometry X} {b : HybridGeometry Y} {c : HybridGeometry Z}
    {o : Orientation X} {o' : Orientation Y}
    {f f' : X → Y} {x : X} {y : Y} {z : Z}
    {L : E →L[ℝ] F} {M : F →L[ℝ] G}
    {B C : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem MatchesUnderLinearMap.refl (a : HybridGeometry X) (x : X) :
    MatchesUnderLinearMap a a x x (ContinuousLinearMap.id ℝ _) :=
  ⟨(Gram.pull_id _).symm, rfl, fun _ => (TwistedAlmostKahler.pull_id _).symm⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ G] [MeasurableSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [LocallyCompactSpace Z] [BorelSpace Z] [Unparameterized Z] [RegularModel Z ⊤] in
public theorem MatchesUnderLinearMap.trans (h : MatchesUnderLinearMap a b x y L)
    (k : MatchesUnderLinearMap b c y z M) :
    MatchesUnderLinearMap a c x z (M ∘L L) := by
  refine ⟨?_, h.σ.trans k.σ, fun hx => ?_⟩
  · rw [h.g, k.g, Gram.pull_pull]
  · rw [h.almostKahler hx, k.almostKahler (h.σ ▸ hx), TwistedAlmostKahler.pull_comp]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [FiniteDimensional ℝ G] [MeasurableSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [LocallyCompactSpace Z] [BorelSpace Z] [Unparameterized Z] [RegularModel Z ⊤] in
public theorem MatchesUnderLinearMap.cancel_right (h : MatchesUnderLinearMap b c y z M) :
    MatchesUnderLinearMap a b x y L ↔ MatchesUnderLinearMap a c x z (M ∘L L) := by
  refine ⟨fun k => k.trans h, fun k => ?_⟩
  have e := k.σ.trans h.σ.symm
  refine ⟨?_, e, fun hx => ?_⟩
  · rw [k.g, h.g, Gram.pull_pull]
  · rw [k.almostKahler hx, h.almostKahler (e ▸ hx), TwistedAlmostKahler.pull_comp]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
public theorem MatchesUnderLinearMap.symm (h : MatchesUnderLinearMap a b x y L)
    (hL : L.IsInvertible) : MatchesUnderLinearMap b a y x L.inverse := by
  rw [h.cancel_right, hL.self_comp_inverse]
  exact .refl ..

omit [FiniteDimensional ℝ G] [MeasurableSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [LocallyCompactSpace Z] [BorelSpace Z] [Unparameterized Z] [RegularModel Z ⊤] [FiniteDimensional ℝ E]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
public theorem MatchesUnderLinearMap.cancel_left (h : MatchesUnderLinearMap a b x y L)
    (hL : L.IsInvertible) :
    MatchesUnderLinearMap b c y z M ↔ MatchesUnderLinearMap a c x z (M ∘L L) := by
  refine ⟨fun k => h.trans k, fun k => ?_⟩
  have h' := (h.symm hL).trans k
  rwa [ContinuousLinearMap.comp_assoc, hL.self_comp_inverse,
    ContinuousLinearMap.comp_id] at h'

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤]

public theorem matches_pull (f : X → Y) (b : HybridGeometry Y) : Matches (b.pull f) b f :=
  fun _ => ⟨rfl, rfl, fun _ => rfl⟩

public theorem Matches.g (h : a.Matches b f) : a.g = b.g.pull f :=
  funext fun x => (h x).g

public theorem Matches.σ (h : a.Matches b f) : a.σ = b.σ ∘ f :=
  funext fun x => (h x).σ

public theorem Matches.energyCutoff (h : a.Matches b f) : a.energyCutoff = b.energyCutoff ∘ f :=
  funext fun x => congrArg (fun s => smoothStep (s - 0.6)) (h x).σ

end

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem MatchesAt.refl (a : HybridGeometry X) (x : X) : MatchesAt a a id x := by
  unfold MatchesAt
  rw [diff_id]
  exact MatchesUnderLinearMap.refl ..

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem Matches.refl (a : HybridGeometry X) : Matches a a id :=
  MatchesAt.refl a

section
variable {g : Y → Z}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ G] [MeasurableSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [LocallyCompactSpace Z] [BorelSpace Z] [Unparameterized Z] in
public theorem MatchesAt.trans (h : a.MatchesAt b f x) (k : b.MatchesAt c g (f x))
    (hf : SmoothAt ⊤ f x) (hg : SmoothAt ⊤ g (f x)) :
    a.MatchesAt c (g ∘ f) x := by
  unfold MatchesAt
  rw [diff_comp (hg.of_le le_top) (hf.of_le le_top)]
  exact MatchesUnderLinearMap.trans h k

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ G] [MeasurableSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [LocallyCompactSpace Z] [BorelSpace Z] [Unparameterized Z] in
public theorem Matches.trans (h : a.Matches b f) (k : b.Matches c g)
    (hf : Smooth ⊤ f) (hg : Smooth ⊤ g) :
    a.Matches c (g ∘ f) :=
  fun x => (h x).trans (k _) (hf _) (hg _)

end

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel
    Y ⊤] in
public theorem MatchesAt.congr (h : a.MatchesAt b f x) (hff : f' =ᶠ[𝓝 x] f) :
    a.MatchesAt b f' x := by
  unfold MatchesAt
  rw [hff.eq_of_nhds, diff_congr hff]
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
public theorem MatchesAt.axis (h : a.MatchesAt b f x) (hx : 0 < a.σ x) :
    (a.kahlerData x).axis = Alternating.pull (diff f x) '' (b.kahlerData (f x)).axis := by
  rw [h.almostKahler hx, TwistedAlmostKahler.axis_pull]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
public theorem MatchesAt.torsion (h : a.MatchesAt b f x) (hx : 0 < a.σ x)
    (hL : (diff f x).IsInvertible) :
    TwistedAlmostKahler.torsion (a.g x) (a.kahlerData x) = TwistedAlmostKahler.torsion (b.g (f x)) (b.kahlerData (f x)) := by
  rw [h.g, h.almostKahler hx, TwistedAlmostKahler.torsion_pull _ _ _ hL]

-- Transfer

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ F] in
public theorem RegularAt.transfer (h : b.RegularAt o' (f x))
    (hf : SmoothAt ⊤ f x)
    (hp : ∀ᶠ z in 𝓝 x, Fredholm.LinearOrientation.Pos (o z) (o' (f z)) (diff f z))
    (hm : ∀ᶠ z in 𝓝 x, a.MatchesAt b f z) :
    a.RegularAt o x := by
  have hi := hp.self_of_nhds.isInvertible
  have hg : a.g =ᶠ[𝓝 x] b.g.pull f := hm.mono fun _ hz => hz.g
  have he : a.σ =ᶠ[𝓝 x] b.σ ∘ f := hm.mono fun _ hz => hz.σ
  have hs : SmoothAt ⊤ a.σ x := (h.σ.comp hf).congr_of_eventuallyEq he
  have hpull : (b.g.pull f).SmoothMetricAt ⊤ x := h.g.pullRiem hf hi.injective
  refine ⟨hpull.congr_of_eventuallyEq_insert (hg.filter_mono nhdsWithin_le_nhds),
    hs, fun hx => ?_⟩
  have hb := h.almostKahler (hm.self_of_nhds.σ ▸ hx)
  refine (hb.pull hf hi).congr ?_ hg ?_
  · exact hp.mono fun z hz => ((Fredholm.LinearOrientation.cmap (diff f z)).eq_symm_apply).mpr hz.cmap_eq
  · filter_upwards [hm, hs.continuousAt.eventually (lt_mem_nhds hx)] with z hz hpos
    exact hz.almostKahler hpos

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ F] in
public theorem Regular.transfer (h : b.Regular o')
    (hf : Smooth ⊤ f) (hp : o.PreservesOrientation o' f) (hm : a.Matches b f) :
    a.Regular o :=
  fun x => (h _).transfer (hf x) (.of_forall fun z => hp z trivial) (.of_forall hm)

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]

public theorem scalar_eq (hm : ∀ᶠ z in 𝓝 x, a.MatchesAt b f z)
    (hf : SmoothAt ⊤ f x) (hL : (diff f x).IsInvertible)
    (hb : b.g.SmoothMetricAt ⊤ (f x)) :
    a.g.scalar x = b.g.scalar (f x) := by
  have he : a.g =ᶠ[𝓝 x] b.g.pull f := hm.mono fun _ hz => hz.g
  exact
    (Riemannian.scalarWithin_congr (mem_univ x) .rfl
      (he.filter_mono nhdsWithin_le_nhds)).trans
    (Riemannian.scalarWithin_pullWithin (mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (hf.of_le le_top) (.of_forall fun _ => trivial) hL (hb.of_le le_top))

public theorem BoundAt.transfer (h : b.BoundAt B C (f x)) (hb : b.RegularAt o' (f x))
    (hf : SmoothAt ⊤ f x) (hL : (diff f x).IsInvertible)
    (hm : ∀ᶠ z in 𝓝 x, a.MatchesAt b f z) :
    a.BoundAt B C x := by
  have he : a.σ =ᶠ[𝓝 x] b.σ ∘ f := hm.mono fun _ hz => hz.σ
  have hx := hm.self_of_nhds
  refine ⟨hx.σ.symm ▸ h.σ, ?_, ?_, ?_⟩
  · intro v
    rw [diff_congr he, diff_comp (hb.σ.of_le le_top) (hf.of_le le_top), hx.g]
    exact h.dσ (diff f x v)
  · intro hx'
    rw [scalar_eq hm hf hL hb.g]
    exact h.scalar (hx.σ ▸ hx')
  · intro hx'
    rw [hx.g, hx.almostKahler hx']
    exact (h.almostKahler (hx.σ ▸ hx')).pull _ hL

public theorem Bound.transfer (h : b.Bound B C) (hb : b.Regular o')
    (hf : Smooth ⊤ f) (hL : ∀ x, (diff f x).IsInvertible) (hm : a.Matches b f) :
    a.Bound B C :=
  fun x => (h _).transfer (hb _) (hf x) (hL x) (.of_forall hm)

end

-- Transfer through local inverses

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]

public theorem MatchesAt.inv (h : a.MatchesAt b f x)
    {g : Y → X} (hg : LocalInverseAt ⊤ f g x) :
    b.MatchesAt a g (f x) := by
  have hs : LocalInverseAt 1 f g x := hg.of_le le_top
  have hi : diff f x ∘L diff g (f x) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext hs.diff_right
  unfold MatchesAt
  rw [hg.eq, MatchesUnderLinearMap.cancel_right h, hi]
  exact .refl ..

public theorem eventually_matches_inv (hm : ∀ᶠ z in 𝓝 x, a.MatchesAt b f z)
    {g : Y → X} (hg : LocalInverseAt ⊤ f g x) :
    ∀ᶠ z in 𝓝 (f x), b.MatchesAt a g z := by
  rw [← hg.localDiffeomorphismAt.map_nhds_eq, eventually_map]
  exact (hm.and hg.eventually).mono fun _ ⟨hz, hz'⟩ => hz.inv hz'

private lemma eventually_pos_inv {g : Y → X} (hg : LocalInverseAt ⊤ f g x)
    (hp : ∀ᶠ z in 𝓝 x, Fredholm.LinearOrientation.Pos (o z) (o' (f z)) (diff f z)) :
    ∀ᶠ y in 𝓝 (f x), Fredholm.LinearOrientation.Pos (o' y) (o (g y)) (diff g y) := by
  rw [← hg.localDiffeomorphismAt.map_nhds_eq, eventually_map]
  filter_upwards [hp, hg.eventually] with z hz hg'
  rw [hg'.eq]
  have hs : LocalInverseAt 1 f g z := hg'.of_le le_top
  exact Fredholm.LinearOrientation.Pos.symm (e := hs.diffEquiv) hz

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
public theorem goodAt_iff (hf : LocalDiffeomorphismAt ⊤ f x)
    (hm : ∀ᶠ z in 𝓝 x, a.MatchesAt b f z)
    (hp : ∀ᶠ z in 𝓝 x, Fredholm.LinearOrientation.Pos (o z) (o' (f z)) (diff f z)) :
    a.RegularAt o x ↔ b.RegularAt o' (f x) := by
  refine ⟨fun ha => ?_, fun hb => hb.transfer hf.smoothAt hp hm⟩
  obtain ⟨g,hg⟩ := hf
  have ha' : a.RegularAt o (g (f x)) := hg.eq.symm ▸ ha
  exact ha'.transfer hg.inv_smoothAt (eventually_pos_inv hg hp)
    (eventually_matches_inv hm hg)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
public theorem carry_iff (hf : LocalDiffeomorphismAt ⊤ f x)
    (hm : ∀ᶠ z in 𝓝 x, a.MatchesAt b f z)
    (hp : ∀ᶠ z in 𝓝 x, Fredholm.LinearOrientation.Pos (o z) (o' (f z)) (diff f z)) :
    (a.RegularAt o x ∧ a.BoundAt B C x) ↔ (b.RegularAt o' (f x) ∧ b.BoundAt B C (f x)) := by
  have hiff := goodAt_iff hf hm hp
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨g,hg⟩ := hf
    have ha' : a.RegularAt o (g (f x)) := hg.eq.symm ▸ ha
    have hb' : a.BoundAt B C (g (f x)) := hg.eq.symm ▸ hb
    exact ⟨hiff.mp ha, hb'.transfer ha' hg.inv_smoothAt
      ((eventually_pos_inv hg hp).self_of_nhds.isInvertible)
      (eventually_matches_inv hm hg)⟩
  · rintro ⟨hb,hb'⟩
    exact ⟨hiff.mpr hb, hb'.transfer hb hf.smoothAt hp.self_of_nhds.isInvertible hm⟩

end Yamabe.Localization.HybridGeometry

end
end OAI

namespace OAI

/-! Transfer geometry by pullback. -/

set_option autoImplicit false
public section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
venues Y F
venues Z G
variable {a a' : HybridGeometry X} {b : HybridGeometry Y} {c : HybridGeometry Z}
    {o : Orientation X} {o' : Orientation Y}
    {f f' : X → Y} {x : X} {y : Y} {z : Z}
    {L : E →L[ℝ] F} {M : F →L[ℝ] G}
    {B C : ℝ}

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤]

end

variable {g : Y → Z}

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]

end

end Yamabe.Localization.HybridGeometry

end

end OAI
