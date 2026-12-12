module

public import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.An.Henselian
import OAI.NumberTheory.Transcendence.Geo.An.HolOs
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial

/-!
# Étale maps are analytic-local isomorphisms

First we lift a solution over holomorphic germs by henselianity, then spread by
finite presentation to get an actual local section. Local injectivity via diagonal.
-/

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory

namespace AlgebraicGeometry

namespace Sp

variable {R S : Type} [CommRing R] [CommRing S]
  {T : Type} [TopologicalSpace T] [Plots T] {t : T}

private def holGermHom {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t) :
    R →+* HolOs t where
  toFun a := holGerm t fun z => u z a
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; exact holGerm_add (hu.apply a) (hu.apply b)
  map_mul' a b := by simp only [map_mul]; exact holGerm_mul (hu.apply a) (hu.apply b)

private theorem factor {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    (f : R →+* S) (hf : Function.Surjective f) (hfg : (RingHom.ker f).FG)
    (v : S →+* HolOs t) (he : holGermHom hu = v.comp f) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = HolRing.value.toRingHom.comp v ∧
      ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  obtain ⟨s,hs⟩ := hfg
  have hz : ∀ᶠ z in 𝓝 t, ∀ r ∈ s, u z r = 0 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have hr0 : f r = 0 := RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
    apply (holGerm_eq_iff (hu.apply r) regAt_const).mp
    change holGermHom hu r = _
    rw [he, RingHom.comp_apply, hr0, holGerm_const, map_zero, map_zero]
  classical
  let w := fun z => if h : RingHom.ker f ≤ RingHom.ker (u z) then
      f.liftOfSurjective hf ⟨u z,h⟩ else HolRing.value.toRingHom.comp v
  have hw : ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
    filter_upwards [hz] with z hz'
    have h : RingHom.ker f ≤ RingHom.ker (u z) := by rw [← hs]; exact Ideal.span_le.mpr hz'
    simp only [w, dite_eq_left h, RingHom.liftOfSurjective_comp]
  refine ⟨w, ?_, ?_, hw⟩
  · rw [regAt_pi']
    filter_upwards [eventually_eventually_nhds.mpr hw, hu.eventually] with z h hz b
    obtain ⟨r,rfl⟩ := hf b
    exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
  · apply (RingHom.cancel_right hf).mp
    rw [hw.self_of_nhds, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun r => (value_holGerm (hu.apply r)).symm

open MvPolynomial in
private theorem exists_lift {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    {f : R →+* S} (hf : f.Smooth) {x : S →+* ℂ} (hx : x.comp f = u t) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = x ∧ ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  have := HolRing.henselianLocalRing (HolOs t)
  have surj : Function.Surjective (HolRing.value (A := HolOs t)).toRingHom :=
    fun c => ⟨algebraMap ℂ _ c, HolRing.value.commutes c⟩
  have : IsLocalHom (HolRing.value (A := HolOs t)).toRingHom :=
    ⟨fun _ hx => HolRing.isUnit_iff.mpr hx.ne_zero⟩
  obtain ⟨v,rfl,hv⟩ := hf.exists_lift_henselian surj (y := holGermHom hu)
    (hx.trans (RingHom.ext fun r => (value_holGerm (hu.apply r)).symm))
  let := f.toAlgebra
  have : Algebra.Smooth R S := hf
  obtain ⟨n,P,hP,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let y := fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
  have hy : HolAt (fun z => (y z : _ → ℂ)) t := Sp.regAt_pt_iff.mp
    (regAt_pt_mvEval₂Hom hu (RegAt.pi fun _ => HolOs.holAt_rep _))
  have yc (z) : (y z).comp C = u z := eval₂Hom_comp_C ..
  have Pc : P.toRingHom.comp C = f := P.comp_algebraMap
  have he : holGermHom hy = v.comp P.toRingHom := by
    refine ringHom_ext' ?_ fun i => ?_
    · rw [RingHom.comp_assoc, Pc, hv]
      exact RingHom.ext fun r => holGerm_congr (.of_forall fun z => DFunLike.congr_fun (yc z) r)
    · change holGerm t (fun z => y z (X i)) = v (P (X i))
      simp [y]
  obtain ⟨w,hw,hw0,e⟩ := factor hy P.toRingHom hP hfg v he
  exact ⟨w,hw,hw0, e.mono fun z h => by rw [← Pc, ← RingHom.comp_assoc, h, yc]⟩

private theorem lift_pt {f : R →+* S} (hf : f.Smooth)
    {u : T → (Sp R).pt ℂ} (hu : HolAt u t)
    {x : (Sp S).pt ℂ} (hx : (Sp.map f).pt x = u t) :
    ∃ w, HolAt w t ∧ w t = x ∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u := by
  have h : x.toRingHom.comp f = (u t).toRingHom := by rw [← hx, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨w,hw,hw0,e⟩ := exists_lift (Sp.regAt_point_iff.mp hu) hf h
  refine ⟨fun z => Sp.pt (w z), Sp.regAt_pt_iff.mpr hw,
    by simp only [hw0,Sp.pt_toRingHom], e.mono fun z he => ?_⟩
  rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, he, Sp.pt_toRingHom]

end Sp

namespace Scheme.Hom

variable {X Y : Scheme.{0}} {f : X ⟶ Y}

section
variable {x : X.pt ℂ}

public theorem holIsoAt_pt_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X.pt ℂ) :
    HolIsoAt f.pt x :=
  letI := Nonempty.intro x
  f.ptOpenChart.holIsoAt (by simp)


public theorem SmoothAt.exists_ptSection (h : f.SmoothAt x.support) :
    ∃ g : Y.pt ℂ → X.pt ℂ, HolAt g (f.pt x) ∧ g (f.pt x) = x ∧
      f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id := by
  obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp]
  obtain ⟨u,hu,l,r⟩ := (i.holIsoAt_pt_of_isOpenImmersion ((Sp.map p).pt x)).exists_inverse
  obtain ⟨w,hw,hw0,hew⟩ := Sp.lift_pt hp hu l.self_of_nhds.symm
  refine ⟨j.pt ∘ w, (j.regAt_pt _).comp hw, congrArg j.pt hw0, ?_⟩
  refine EventuallyEq.trans ?_ r
  filter_upwards [hew] with z he
  rw [Function.comp_apply, Function.comp_apply, ← pt.pt_comp, ← e, pt.pt_comp,
    Function.comp_apply, ← he]
  rfl

public theorem SmoothAt.map_nhds_pt (h : f.SmoothAt x.support) :
    map f.pt (𝓝 x) = 𝓝 (f.pt x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_ptSection
  refine le_antisymm f.continuous_pt.continuousAt ?_
  have h' : Tendsto g (𝓝 (f.pt x)) (𝓝 x) := hg.continuousAt.tendsto.trans_eq (congrArg _root_.nhds l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.pt) h'

public theorem isOpenMap_pt (f : X ⟶ Y) [Smooth f] :
    IsOpenMap (f.pt : X.pt ℂ → _) :=
  IsOpenMap.of_nhds_le fun _ => (f.smoothAt _).map_nhds_pt.ge

public theorem holIsoAt_pt (f : X ⟶ Y) [Etale f] (x : X.pt ℂ) :
    HolIsoAt f.pt x := by
  obtain ⟨g,hg,l,r⟩ := (f.smoothAt x.support).exists_ptSection
  refine ⟨f.regAt_pt _,g,hg,?_,r⟩
  obtain ⟨U,hU,hx,hi⟩ := f.isLocallyInjective_pt x
  have hc := f.continuous_pt.continuousAt (x := x)
  have ht : Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
    (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
  filter_upwards [hc.tendsto.eventually r, hU.eventually_mem hx,
    ht.eventually (hU.eventually_mem hx)] with z e hz hz'
  exact hi hz' hz e

public theorem EtaleAt.holIsoAt_pt (h : f.EtaleAt x.support) : HolIsoAt f.pt x := by
  obtain ⟨U,hx,he⟩ := h.nhds
  obtain ⟨x,rfl⟩ : ∃ z, U.ι.pt z = x :=
    ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  exact (U.ι.holIsoAt_pt_of_isOpenImmersion x).comp_iff.mp
    (((U.ι ≫ f).holIsoAt_pt x).congr (.of_forall fun _ => pt.pt_comp ..))

public theorem isLocalHomeomorph_pt (f : X ⟶ Y) [Etale f] :
    IsLocalHomeomorph (f.pt : X.pt ℂ → _) :=
  HolIsoAt.isLocalHomeomorph f.holIsoAt_pt

end

variable {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
  {x : π.An s}

private theorem anSectionAux {g : Y.pt ℂ → X.pt ℂ}
    (w : f ≫ π' = π)
    (hg : HolAt g (f.pt x.1)) (l : g (f.pt x.1) = x.1)
    (r : f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
    ∃ h, HolAt h (f.an w x) ∧ h (f.an w x) = x ∧
      f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
      ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
  classical
  let h := fun y : π'.An s => if hy : π.pt (g y.1) = s then (⟨_,hy⟩ : π.An s) else x
  have er : ∀ᶠ y in 𝓝 (f.an w x), f.pt (g y.1) = y.1 :=
    (continuous_subtype_val.continuousAt (x := f.an w x)).tendsto.eventually r
  have eh : ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
    filter_upwards [er] with y he
    have hy : π.pt (g y.1) = s := by rw [← w, pt.pt_comp, he]; exact y.2
    simp [h,hy]
  refine ⟨h,regAt_subtype.mpr ((hg.comp (f := Subtype.val) (x := f.an w x) regAt_subtype_val).congr
      (eh.mono fun _ e => e.symm)),
    Subtype.ext (eh.self_of_nhds.trans l), ?_,eh⟩
  filter_upwards [er,eh] with y er e
  exact Subtype.ext ((congrArg f.pt e).trans er)

public theorem SmoothAt.exists_anSection (h : f.SmoothAt x.1.support)
    (w : f ≫ π' = π) :
    ∃ g, HolAt g (f.an w x) ∧ g (f.an w x) = x ∧
      f.an w ∘ g =ᶠ[𝓝 (f.an w x)] id :=
  let ⟨_,hg,l,r⟩ := h.exists_ptSection
  let ⟨_,a,b,c,_⟩ := anSectionAux (x := x) w hg l r
  ⟨_,a,b,c⟩

public theorem SmoothAt.map_nhds_an (h : f.SmoothAt x.1.support)
    (w : f ≫ π' = π) :
    map (f.an w) (𝓝 x) = 𝓝 (f.an w x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_anSection w
  refine le_antisymm (f.continuous_an w).continuousAt ?_
  have h' : Tendsto g (𝓝 (f.an w x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg _root_.nhds l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.an w) h'

variable (f) in
public theorem isOpenMap_an [Smooth f] (w : f ≫ π' = π) :
    IsOpenMap (f.an (s := s) w) :=
  IsOpenMap.of_nhds_le fun _ => ((f.smoothAt _).map_nhds_an w).ge

public theorem EtaleAt.holIsoAt_an (h : f.EtaleAt x.1.support)
    (w : f ≫ π' = π) : HolIsoAt (f.an w) x := by
  obtain ⟨g,hg,l,r⟩ := h.holIsoAt_pt.exists_inverse
  obtain ⟨a,ha,_,r',e⟩ := anSectionAux (x := x) w hg l.self_of_nhds r
  refine ⟨f.regAt_an w _,a,ha,?_,r'⟩
  filter_upwards [(f.continuous_an w).continuousAt.tendsto.eventually e,
    continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
  exact Subtype.ext (he.trans hl)

variable (f)

public theorem holIsoAt_an [Etale f] (w : f ≫ π' = π) (x : π.An s) :
    HolIsoAt (f.an w) x :=
  (f.etaleAt _).holIsoAt_an w

public theorem isLocalHomeomorph_an [Etale f] (w : f ≫ π' = π) :
    IsLocalHomeomorph (f.an (s := s) w) :=
  HolIsoAt.isLocalHomeomorph (f.holIsoAt_an w)

end Scheme.Hom

end AlgebraicGeometry
