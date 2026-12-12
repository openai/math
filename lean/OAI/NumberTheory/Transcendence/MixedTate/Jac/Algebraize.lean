module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.MeromorphicPoint
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Based
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkPt

/-!
# Algebraization criterion on open curves

Use a quasi-projective embedding, solve extension locally in
projective space, then recover the algebraic map by factoring
through the immersion.

This is tailored to `Based.IsAlg`, maps from curves originally
defined over qbar to targets over ℂ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Analytic
open Filter Set Topology

/-- Lift through an immersion on checking range pointwise. -/
lemma immersion_lift {U Y Z : SchFT ℂ} [AlgebraicGeometry.IsReduced U.X]
    (i : Y ⟶ Z) [IsImmersion i.hom] (f : U ⟶ Z)
    (u : U.pt cfiber → Y.pt cfiber) (w : ∀ x, i.pt (u x) = f.pt x) :
    ∃ g : U ⟶ Y, ∀ x, u x = g.pt x := by
  obtain ⟨T,h,j,_,_,e⟩ := IsImmersion.isImmersion_iff_exists.mp ‹IsImmersion i.hom›
  have hx (x : U.pt cfiber) : j.pt (h.pt (u x).val) = f.hom.pt x.val := by
    rw [← Scheme.pt.pt_comp, e]
    exact congrArg Subtype.val (w x)
  have hof : range f.hom ⊆ range j := by
    rw [range_subset_iff]
    intro z
    by_contra hz
    obtain ⟨x,hx'⟩ := SFT.exists_ratPt_mem (X := U) ⟨z,hz⟩
      ((j.isOpenEmbedding.isOpen_range.preimage f.hom.continuous).isClosed_compl.isLocallyClosed)
    apply hx'
    exact ⟨_, (Scheme.pt.support_pt j _).symm.trans
      ((congrArg Scheme.pt.support (hx x)).trans (Scheme.pt.support_pt _ _))⟩
  let m := IsOpenImmersion.lift j f.hom hof
  have em : m ≫ j = f.hom := IsOpenImmersion.lift_fac ..
  have hm (x : U.pt cfiber) : h.pt (u x).val = m.pt x.val := by
    apply j.pt_injective; rw [hx, ← Scheme.pt.pt_comp, em]
  have hcm : range m ⊆ range h := by
    rw [range_subset_iff]
    intro z
    by_contra hz
    obtain ⟨x,hx'⟩ := SFT.exists_ratPt_mem (X := U) ⟨z,hz⟩
      ((h.isClosedEmbedding.isClosed_range.preimage m.continuous).isOpen_compl.isLocallyClosed)
    apply hx'
    exact ⟨_, (Scheme.pt.support_pt h _).symm.trans
      ((congrArg Scheme.pt.support (hm x)).trans (Scheme.pt.support_pt _ _))⟩
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced m h hcm
  have go : g ≫ Y.π = U.π := by
    rw [← i.over, ← Category.assoc, ← e, ← Category.assoc g h, hg, em, f.over]
  refine ⟨⟨g,go⟩, fun x => Subtype.ext ?_⟩
  change (u x).val = g.pt x.val
  exact h.pt_injective (by rw [hm, ← Scheme.pt.pt_comp, hg])

variable {U X : SchFT qbar} {Y : SchFT ℂ}

def afterBC (X : SchFT qbar) : (X.baseChange cq).pt cfiber ≃ X.pt qfiber :=
  (X.cart cq).ptEquiv' cq_cfiber

lemma hol_afterBC (x : (X.baseChange cq).pt cfiber) : HolAt (afterBC X) x :=
  regAt_subtype.mpr (((X.cart cq).hom.regAt_pt x.val).comp regAt_subtype_val)

lemma bc_sq_general (j : U ⟶ X) (x : (U.baseChange cq).pt cfiber)
    {t} (e : cq.pt cfiber = t) :
    (X.cart cq).ptEquiv' e ((j.baseChange cq).pt x) =
      j.pt ((U.cart cq).ptEquiv' e x) := by
  subst t
  exact SFT.baseChange_pt j cq x

lemma baseChange_square (j : U ⟶ X) (x : (U.baseChange cq).pt cfiber) :
    afterBC X ((j.baseChange cq).pt x) = j.pt (afterBC U x) :=
  bc_sq_general j x cq_cfiber

lemma smooth_bc (X : SchFT qbar) [Smooth X.π] : Smooth (X.baseChange cq).π :=
  MorphismProperty.of_isPullback (P := @Smooth) (X.cart cq).pb inferInstance

lemma algebraize [AlgebraizeMap] [Smooth X.π] [IsProjective X.π]
    [IsQuasiProjective Y.π] (f : X.pt qfiber → Y.pt cfiber)
    (hf : ∀ x, HolAt f x) : ∃ g : X.baseChange cq ⟶ Y, ∀ x, f (afterBC X x) = g.pt x := by
  have := smooth_bc X
  have : IsProjective (X.baseChange cq).π := IsProjective.of_isPullback (X.cart cq).pb inferInstance
  obtain ⟨g,w,hg⟩ := AlgebraizeMap.exists_complex (π := (X.baseChange cq).π) (ρ := Y.π)
    (f ∘ afterBC X) (fun x => (hf _).comp (hol_afterBC x))
  exact ⟨⟨g,w⟩, fun x => congrFun hg.symm x⟩

lemma algebraize_open [AlgebraizeMap] [Smooth X.π] [IsProjective X.π]
    [Smooth U.π] [IsQuasiProjective Y.π] (j : U ⟶ X)
    (f : U.pt qfiber → Y.pt cfiber)
    (hf : ∀ (ι : Type) [Finite ι] (i : Y.X ⟶ PSpace ι),
      ∃ g : X.pt qfiber → CP ι, (∀ x, HolAt g x) ∧ ∀ x, g (j.pt x) = i.pt (f x).val) :
    ∃ h : U.baseChange cq ⟶ Y, ∀ x, f (afterBC U x) = h.pt x := by
  obtain ⟨ι,_,i,hi⟩ := IsQuasiProjective.embedding (f := Y.π)
  obtain ⟨g,hg,w⟩ := hf ι i
  have : IsQuasiProjective (PSpace.rel ι (Sp ℂ)).π := IsProjective.isQuasiProjective _
  let g' x := PSpace.relPtLift cfiber (g x)
  have hg' (x) : HolAt g' x := by
    refine regAt_subtype.mpr (Scheme.pt.regAt_prod_iff.mpr ⟨?_,?_⟩)
    · exact regAt_const.congr (Eventually.of_forall fun x => (g' x).property.symm)
    · exact (hg x).congr (Eventually.of_forall fun x => (PSpace.relPt_lift ..).symm)
  obtain ⟨h,hh⟩ := algebraize g' hg'
  have := smooth_bc U
  have := Smooth.isReduced (U.baseChange cq).π
  have : IsImmersion (PSpace.relLift Y i).hom := hi
  apply immersion_lift (PSpace.relLift Y i) (j.baseChange cq ≫ h)
  intro x
  change (PSpace.relLift Y i).pt (f (afterBC U x)) = h.pt ((j.baseChange cq).pt x)
  rw [← hh, baseChange_square]
  apply PSpace.relPt_injective
  rw [PSpace.relPt_relLift, ← w]
  exact (PSpace.relPt_lift ..).symm

lemma curve_chart (h : IsCurve X) (x : X.pt qfiber) :
    ∃ e : Chart ℂ (X.pt qfiber), 0 ∈ e.source ∧ e 0 = x := by
  have := h.smooth
  have hx : HasDim x 1 := by simpa only [h.dim] using X.π.hasDim_an x
  obtain ⟨c,hx⟩ := hx
  let L : Cn 1 ≃L[ℂ] ℂ := (LinearEquiv.ofFinrankEq _ _ (by simp [Cn])).toContinuousLinearEquiv
  let c' := c.trans (Chart.ofCLE L)
  have hx' : x ∈ c'.source := ⟨hx, by simp⟩
  let s : Chart ℂ ℂ := RegChart.ofHomeomorph (Homeomorph.addLeft (c' x))
    (fun _ => regAt_const.add regAt_id) (fun _ => regAt_const.add regAt_id)
  have hs : s 0 = c' x := add_zero _
  refine ⟨s.trans c'.symm, ⟨trivial, ?_⟩, ?_⟩
  · change s 0 ∈ c'.target
    exact hs.symm ▸ c'.map_source hx'
  · rw [RegChart.coe_trans, Function.comp_apply, hs, c'.left_inv hx']

variable {J : Type} [Finite J] {d : J → (SFT.base (Sp qbar) ⟶ X)} {j : U ⟶ X}

lemma chart_eventually_mem (h : IsCurveCap d j) (e : Chart ℂ (X.pt qfiber))
    (he : 0 ∈ e.source) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), e z ∈ range j.pt := by
  have hcomp : Set.Finite (range (j.pt : U.pt qfiber → X.pt qfiber))ᶜ := by
    have := h.pair.closed
    have := h.pair.openImm
    let m := SFT.markMap d
    let := Finite.of_equiv J (SFT.markPt qfiber J)
    refine (finite_range (m.pt : _ → X.pt qfiber)).subset ?_
    intro x hx
    rw [mem_compl_iff, j.mem_range_analytic_pt, h.pair.range, mem_compl_iff, not_not] at hx
    exact (m.mem_range_analytic_pt _).mpr hx
  have hcl := (hcomp.sdiff (t := {e 0})).isClosed
  have hne := hcl.isOpen_compl.eventually_mem (x := e 0) (fun hx => hx.2 rfl)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(e.continuousAt he).eventually hne, e.eventually_left_inv he] with z hz hez hze
  by_contra hy
  apply hz
  refine ⟨hy,fun heq => hze ?_⟩
  exact hez.symm.trans ((congrArg e.symm (show e z = e 0 from heq)).trans (e.left_inv he))

/-- A punctured-disk germ mapping into the open curve,
extending to the compactification. -/
def Disk (j : U ⟶ X) (φ : ℂ → U.pt qfiber) : Prop :=
  ∃ b : ℂ → X.pt qfiber, HolAt b 0 ∧ j.pt ∘ φ =ᶠ[𝓝[≠] (0 : ℂ)] b

lemma Disk.eventually_hol [IsOpenImmersion j.hom] {φ : ℂ → U.pt qfiber}
    (h : Disk j φ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HolAt φ z := by
  obtain ⟨b,hb,he⟩ := h
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), b =ᶠ[𝓝 z] j.pt ∘ φ := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr he.symm, self_mem_nhdsWithin] with z hz hz'
    rwa [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hz')] at hz
  filter_upwards [hnear, hb.eventually.filter_mono nhdsWithin_le_nhds] with z hz hol
  exact (j.hom.regAt_an_comp_iff j.over).mp (hol.congr hz)

lemma extend_hol {T : Type} [TopologicalSpace T] [Plots T]
    (h : IsCurveCap d j) (f : U.pt qfiber → T) (hf : ∀ x, HolAt f x)
    (hd : ∀ φ, Disk j φ → ∃ g, HolAt g 0 ∧ g =ᶠ[𝓝[≠] (0 : ℂ)] f ∘ φ) :
    ∃ g : X.pt qfiber → T, (∀ x, HolAt g x) ∧ ∀ x, g (j.pt x) = f x := by
  classical
  have := h.curve.conn
  have := h.pair.openImm
  let k : X.pt qfiber → U.pt qfiber := Function.invFun j.pt
  choose e he e0 using curve_chart h.compact.toIsCurve
  have hdisk (x) : Disk j (k ∘ (e x)) :=
    ⟨_, (e x).regAt (he x),
     (chart_eventually_mem h _ (he x)).mono fun _ hz => Function.invFun_eq hz⟩
  choose p hol hp using fun x => hd _ (hdisk x)
  let g x := if x ∈ range j.pt then f (k x) else p x 0
  have w (u) : g (j.pt u) = f u := by
    unfold g
    rw [ite_eq_left (mem_range_self _)]
    exact congrArg f (Function.leftInverse_invFun (j.isOpenEmbedding_pt qfiber).injective u)
  refine ⟨g, fun x => ?_, w⟩
  by_cases hx : x ∈ range j.pt
  · obtain ⟨u,rfl⟩ := hx
    let c : Chart (U.pt qfiber) (X.pt qfiber) := j.hom.anOpenChart j.over
    have hu : u ∈ c.source := by unfold c; rw [Scheme.Hom.anOpenChart_source]; trivial
    exact (c.regAt_comp_iff le_rfl hu).mp
      ((hf u).congr (Eventually.of_forall fun y => (w y).symm))
  · rw [← e0 x]
    refine ((e x).regAt_comp_iff le_rfl (he x)).mp ((hol x).congr ?_)
    have hev : p x =ᶠ[𝓝[≠] (0 : ℂ)] g ∘ (e x) := by
      filter_upwards [hp x, chart_eventually_mem h _ (he x)] with z hz hez
      exact hz.trans (ite_eq_left hez).symm
    filter_upwards [eventually_nhdsWithin_iff.mp hev] with z hz
    by_cases hz0 : z = 0
    · rw [hz0, Function.comp_apply, e0]
      exact (ite_eq_right hx).symm
    · exact hz hz0

open MeromorphicPoint

/-- Disk criterion for algebraicity: the map is holomorphic and the
restriction to each punctured disk germ comes from a meromorphic point. -/
theorem algebraize_disk [AlgebraizeMap] [IsQuasiProjective Y.π] (h : IsCurveCap d j)
    (f : U.pt qfiber → Y.pt cfiber) (hf : ∀ x, HolAt f x)
    (hd : ∀ φ, Disk j φ → ∃ y : Y.X.pt R, ∀ᶠ z in 𝓝[≠] (0 : ℂ), y.map (eval z) = (f (φ z)).val) :
    ∃ g : U.baseChange cq ⟶ Y, ∀ x, f (afterBC U x) = g.pt x := by
  have := h.compact.projective
  have := h.compact.smooth
  have := h.curve.smooth
  refine algebraize_open j f fun ι _ i => extend_hol h (fun x => i.pt (f x).val) ?_ ?_
  · intro x
    exact (i.regAt_pt _).comp (regAt_subtype.mp (hf x))
  · intro φ hφ
    obtain ⟨y,hy⟩ := hd φ hφ
    obtain ⟨g,hg,w⟩ := extends_cp (i.pt y)
    refine ⟨g,hg,?_⟩
    filter_upwards [w,hy] with z hz he
    rw [hz, ← Scheme.pt.pt_map, he]
    rfl

end OAI.NumberTheory.Transcendence.MixedTate.Jac
