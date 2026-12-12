module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiLocalExactness
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiTrivialization
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.LocalChartSite
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointedEffacement
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointMaps
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.ProbeEffacement

/-!
# Local Betti comparison on étale charts

Pointed effacement of constant cohomology, together with trivializations of the
Betti cohomology through a fixed degree, computes cohomology locally on the
pointed étale site.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Limits Betti Cell MorphismProperty

namespace LocalChart

variable {K : Type} [Field K] {X : SchFT K} {s : (Sp K).pt ℂ} {U V : Chart X}
  {x : X.pt s}

variable {B : Type} [TopologicalSpace B]
  (g : C(X.pt s, B))

abbrev analyticProbe (U : Chart X) : SpaceOver B :=
  ⟨_, g.comp (mapComplexFiber (toBase U))⟩

abbrev analyticProbeMap (i : V ⟶ U) : analyticProbe g V ⟶ analyticProbe g U :=
  ⟨mapComplexFiber (chartMap i), fun y => congrArg g (show (toBase U).pt ((chartMap i).pt y) = (toBase V).pt y by
    rw [← SFT.pt_comp, chartMap_toBase])⟩

abbrev constantPointProbe (b : B) : SpaceOver B := ⟨Unit, .const _ b⟩

abbrev probePointMap (y : PointLift x U) : constantPointProbe (g x) ⟶ analyticProbe g U :=
  ⟨.const Unit (liftedPoint y), fun _ => congrArg g (toBase_liftedPoint y)⟩

def siteComparison (x : X.pt s) : SiteComparison (chartSite s X) (probeSite B) where
  chart := {
    obj U := analyticProbe g U
    map i := analyticProbeMap g i
    map_id _ := SpaceOver.Hom.ext (ContinuousMap.ext fun z => SFT.pt_id z)
    map_comp i j := SpaceOver.Hom.ext (ContinuousMap.ext fun z =>
      SFT.pt_comp (chartMap i) (chartMap j) z) }
  p := basePoint x
  fiber := constantPointProbe (g x)
  pointMap y := probePointMap g y
  pointMap_naturality _ _ := SpaceOver.Hom.ext (ContinuousMap.ext fun _ => rfl)


theorem effacesConstantCohomology (h : PointedEffacement K) : (siteComparison g x).EffacesConstantCohomology := by
  intro M _ _ k
  constructor
  · intro U y a e
    change PointLift x U at y
    obtain ⟨Y,z,f,w,et,j⟩ := h M (i := k) (scheme U) (liftedPoint (x := x) y) a e
    let α : overSpectrum Y ⟶ U.left := Over.homMk f.hom f.over
    let V : Chart X := ⟨_, α ≫ U.hom, etaleChartProperty.comp_mem _ _
      ⟨et, inferInstanceAs (IsSFT f.hom)⟩ U.prop⟩
    let i : V ⟶ U := ⟨α, rfl⟩
    have r : (toBase V).pt z = x :=
      (SFT.pt_comp f (toBase U) z).trans (by rw [w, toBase_liftedPoint])
    exact ⟨V,pointLift z r,i,liftedPoint_injective w,j⟩
  · intro a
    change (cochain M Unit).H k at a
    obtain ⟨U,⟨y⟩⟩ := (chartSite s X).inhabited (basePoint x)
    refine ⟨U,y,(pull M (.const ((scheme U).pt s) ())).H k a,?_⟩
    change (pull M (.const Unit (liftedPoint y))).H k _ = a
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Betti.pull_comp]
    change (pull M (.id Unit)).H k a = a
    simp

end LocalChart

open LocalChart

variable {K : Type} [Field K] {s : (Sp K).pt ℂ} {X Y : SchFT K} {A : Cell (SFT X.X)}
  (q : Y ⟶ X) [Etale q.hom] {y : Y.pt s} {U V : Chart Y}
  {R : Type} [Ring R] {i : ℤ}


abbrev pointedEtaleNeighborhood (u : PointLift y U) : PointedEtaleNeighborhood (mapComplexFiber q y) where
  Y := scheme U
  y := liftedPoint u
  f := toBase U ≫ q
  et := by rw [SFT.comp_hom]; infer_instance
  d := (mapIntoComplexPoints q).comp (mapComplexFiber (toBase U))
  w _ := congrArg (includeComplexFiber X) (SFT.pt_comp _ _ _)
  pt := congrArg (mapIntoComplexPoints q) (toBase_liftedPoint u)


public theorem bettiLocalExactness (h : PointedEffacement K) (a : BettiStiff A) (y : Y.pt s)
    (r : ℤ) (hr : ∀ j, r ≤ A.deg j)
    (flat : ∀ k, r ≤ k → k ≤ i → Nonempty
      (BettiTrivialization A _ _ R (a.comp (mapIntoComplexPoints (s := s) q)) k)) :
    BettiLocalExactness A R i (mapComplexFiber q y) := by
  let F := siteComparison (.id (Y.pt s)) y
  let N := probeBettiComplex A (SFT.anOver X.X) (mapIntoComplexPoints (s := s) q) R
  have w : F.ComputesStalkCohomology N.presheaf i := (effacesConstantCohomology _ h).computes_probeBettiComplex hr
    (fun k e l => (flat k e l).some)
  let tip := ContinuousMap.const Unit (includeComplexFiber X (mapComplexFiber q y))
  let l := A.evB R i tip () rfl
  have iso : Function.Bijective l :=
    a.bijective R i tip () (Betti.Collapses.iff_exists.mpr ⟨_, continuous_snd,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩) rfl
  have bridge {U} (u : PointLift y U) (b) :
      l ((N.presheaf.map (F.pointMap u).op).H i b) =
        A.evB R i (pointedEtaleNeighborhood q u).d _ (pointedEtaleNeighborhood q u).pt b :=
    A.evB_resB R i tip (pointedEtaleNeighborhood q u).d (.const Unit _) (fun _ => (pointedEtaleNeighborhood q u).pt) () rfl b
  constructor
  · intro x
    obtain ⟨c,rfl⟩ := iso.2 x
    obtain ⟨U,u,b,e⟩ := w.lift c
    exact ⟨pointedEtaleNeighborhood q u,b,(bridge u b).symm.trans (congrArg l e)⟩
  · intro x ex
    obtain ⟨U,⟨u⟩⟩ := (chartSite s Y).inhabited (basePoint y)
    let t := pointedEtaleNeighborhood q u
    let b := A.resB R i _ _ (mapComplexFiber t.f) t.w x
    have e : (N.presheaf.map (F.pointMap u).op).H i b = 0 := by
      refine iso.1 ((bridge u b).trans ((A.evB_resB R i _ _ _ t.w _ t.pt x).trans ?_))
      have eq : mapComplexFiber t.f t.y = mapComplexFiber q y :=
        (SFT.pt_comp (toBase U) q _).trans (congrArg _ (toBase_liftedPoint u))
      exact (DFunLike.congr_fun (A.evS_congr _ R i _ _ _ eq) x).trans (ex.trans (map_zero l).symm)
    obtain ⟨V,v,j,-,k⟩ := w.kill u b e
    let t' := pointedEtaleNeighborhood q v
    refine ⟨t',?_⟩
    have p (z) : t.d (mapComplexFiber (chartMap j) z) = t'.d z :=
      congrArg (mapIntoComplexPoints q) (show (toBase U).pt ((chartMap j).pt z) = (toBase V).pt z by
        rw [← SFT.pt_comp, chartMap_toBase])
    have eq : chartMap j ≫ t.f = t'.f := by
      change _ ≫ toBase U ≫ q = toBase V ≫ q
      rw [← Category.assoc, chartMap_toBase]
    exact ((A.resB_trans R i _ _ _ _ p _ t.w x).symm.trans k)
      |> fun h => (DFunLike.congr_fun (A.resB_congr R i _ _ _ t'.w _ _
        (fun z => (congrArg (fun g => SFT.Hom.pt g z) eq.symm).trans
          (SFT.pt_comp _ _ _))) x).trans h

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
