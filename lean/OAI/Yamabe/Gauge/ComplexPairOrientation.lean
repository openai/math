module

public import OAI.Yamabe.Fredholm.EssentiallyComplexOrientation
public import OAI.Yamabe.Gauge.PairSegments

/-!
# Complex orientations of gauge pairs

An admissible augmentation compatible with the complex structures modulo compact operators
determines the orientation of the pair.
-/

namespace OAI

public section
noncomputable section

open Filter Topology unitInterval

namespace Yamabe.Gauge
open Fredholm Index

variable {G X Y : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P Q : OperatorPair G X Y} {jg : ComplexStructure G} {jx : ComplexStructure X} {jy : ComplexStructure Y}
  {B : X →L[ℝ] G}

namespace OperatorPair

@[expose] def EssentiallyComplex (P : OperatorPair G X Y) (jg : ComplexStructure G) (jx : ComplexStructure X) (jy : ComplexStructure Y) : Prop :=
  EssentiallyComplexLinear P.L jg jx ∧ EssentiallyComplexLinear P.D jx jy

@[expose] def complexGaugeFixing (P : OperatorPair G X Y) (jg : ComplexStructure G) (jx : ComplexStructure X) : X →L[ℝ] G :=
  complexLinearPart P.gaugeFixing jx jg

def essentiallyComplexOrientation (P : OperatorPair G X Y) (jg : ComplexStructure G)
    (jx : ComplexStructure X) (jy : ComplexStructure Y) : P.Orientation :=
  (P.viaRow (P.complexGaugeFixing jg jx)).symm (DetOrientation.essentiallyComplexOrientation _ jx (jy.prod jg))

theorem EssentiallyComplex.augment (h : P.EssentiallyComplex jg jx jy)
    (hB : EssentiallyComplexLinear B jx jg) :
    EssentiallyComplexLinear (P.augment B) jx (jy.prod jg) :=
  h.2.prod hB

theorem EssentiallyComplex.near (h : P.EssentiallyComplex jg jx jy) (hn : P.AgreeModuloCompact Q) :
    Q.EssentiallyComplex jg jx jy :=
  ⟨h.1.congr hn.gauge, h.2.congr hn.eqn⟩

theorem essentiallyComplexLinear_complexGaugeFixing : EssentiallyComplexLinear
    (P.complexGaugeFixing jg jx) jx jg :=
  .of_comm (complexLinearPart_comm _ _ _)

theorem Admissible.complexLinearPart (hb : P.Admissible B) (hl : EssentiallyComplexLinear P.L jg jx) :
    P.Admissible (complexLinearPart B jx jg) := by
  have h : B ∘L P.L ≈ₖ .id ℝ G := hb
  have k : (B ∘L jx.toCLM) ∘L P.L ≈ₖ jg.toCLM :=
    (hl.intertwines_mod_compact.symm.post B).trans (h.pre jg.toCLM)
  have h' : (jg.toCLM ∘L B ∘L jx.toCLM) ∘L P.L ≈ₖ jg.toCLM ∘L jg.toCLM :=
    k.post _
  change Yamabe.complexLinearPart B jx jg ∘L P.L ≈ₖ .id ℝ G
  rw [Yamabe.complexLinearPart, ContinuousLinearMap.smul_comp, ContinuousLinearMap.sub_comp]
  refine ((h.sub h').smul _).trans (.of_eq ?_)
  ext
  simp
  rw [← add_smul]
  norm_num

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem IsFredholm.admissible_complexGaugeFixing (hp : P.IsFredholm)
    (hl : EssentiallyComplexLinear P.L jg jx) :
    P.Admissible (P.complexGaugeFixing jg jx) :=
  hp.fix.complexLinearPart hl

theorem via_essentiallyComplexOrientation (hp : P.IsFredholm) (h : P.EssentiallyComplex jg jx jy)
    (hb : P.Admissible B) (hj : EssentiallyComplexLinear B jx jg) :
    P.viaRow B (P.essentiallyComplexOrientation jg jx jy) = DetOrientation.essentiallyComplexOrientation (P.augment B) jx (jy.prod jg) := by
  have hfix := hp.admissible_complexGaugeFixing h.1
  rw [← hp.viaRow_eq hfix hb, essentiallyComplexOrientation, SignEquiv.apply_symm_apply]
  apply DetOrientation.segmentTransport_essentiallyComplexOrientation _ (h.augment essentiallyComplexLinear_complexGaugeFixing) (h.augment hj)
  intro t
  rw [mix_augment]
  exact hp.augmentation_fredholm (hfix.mix hb t)

end OperatorPair

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

theorem PairOrientationLimit.essentiallyComplexOrientation {T : Type*} {l : Filter T}
    {Ps : T → OperatorPair G X Y} {jgs : T → ComplexStructure G} {jxs : T → ComplexStructure X} {jys : T → ComplexStructure Y}
    (ht : Tendsto Ps l (𝓝 P))
    (hg : Tendsto jgs l (𝓝 jg)) (hx : Tendsto jxs l (𝓝 jx)) (hy : Tendsto jys l (𝓝 jy))
    (hp : P.IsFredholm) (h : P.EssentiallyComplex jg jx jy)
    (hps : ∀ᶠ i in l, (Ps i).IsFredholm)
    (hs : ∀ᶠ i in l, (Ps i).EssentiallyComplex (jgs i) (jxs i) (jys i)) :
    PairOrientationLimit l Ps (fun i => (Ps i).essentiallyComplexOrientation (jgs i) (jxs i) (jys i)) P (P.essentiallyComplexOrientation jg jx jy) := by
  have hb : Tendsto (fun i => (Ps i).complexGaugeFixing (jgs i) (jxs i)) l (𝓝 (P.complexGaugeFixing jg jx)) :=
    tendsto_complexLinearPart (hp.continuousAt_gaugeFixing.tendsto.comp ht) hx hg
  have hfix := hp.admissible_complexGaugeFixing h.1
  unfold OperatorPair.essentiallyComplexOrientation
  exact pairOrientationLimit_via_symm ht hp hps hb hfix
    ((hps.and hs).mono fun _ hi => hi.1.admissible_complexGaugeFixing hi.2.1)
    (DeterminantLimit.essentiallyComplexOrientation (OperatorPair.tendsto_augment ht hb) hx (ComplexStructure.tendsto_prod hy hg)
      (hp.augmentation_fredholm hfix) (h.augment OperatorPair.essentiallyComplexLinear_complexGaugeFixing))

namespace OperatorPair

theorem segmentTransport_essentiallyComplexOrientation (hf : ∀ t : I, (P.segment Q t).IsFredholm)
    (hp : P.EssentiallyComplex jg jx jy) (hq : Q.EssentiallyComplex jg jx jy) :
    P.segmentTransport Q (P.essentiallyComplexOrientation jg jx jy) = Q.essentiallyComplexOrientation jg jx jy := by
  let f (t : I) := P.segment Q t
  have hk (t : I) : (f t).EssentiallyComplex jg jx jy :=
    ⟨(hp.1.smul _).add (hq.1.smul _), (hp.2.smul _).add (hq.2.smul _)⟩
  have hc : Continuous f :=
    continuous_segment continuous_const continuous_const continuous_subtype_val
  have e : (f 0).segmentTransport (f 1) ((f 0).essentiallyComplexOrientation jg jx jy) = (f 1).essentiallyComplexOrientation jg jx jy :=
    segmentTransport_apply (fun t => PairOrientationLimit.essentiallyComplexOrientation (hc.tendsto t)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (hf t) (hk t)
      (.of_forall hf) (.of_forall hk)) (by simp [f])
  have h0 : f 0 = P := by simp [f]
  have h1 : f 1 = Q := by simp [f]
  rwa [h0, h1] at e

theorem AgreeModuloCompact.segmentTransport_essentiallyComplexOrientation
    (hn : P.AgreeModuloCompact Q) (hp : P.IsFredholm) (h : P.EssentiallyComplex jg jx jy) :
    P.segmentTransport Q (P.essentiallyComplexOrientation jg jx jy) = Q.essentiallyComplexOrientation jg jx jy :=
  OperatorPair.segmentTransport_essentiallyComplexOrientation (fun t => hn.isFredholm_segment hp t) h (h.near hn)

variable {G' X' Y' : Type*}
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

  {P' : OperatorPair G' X' Y'} {jg' : ComplexStructure G'} {jx' : ComplexStructure X'} {jy' : ComplexStructure Y'}
  {g : G ≃L[ℝ] G'} {x : X ≃L[ℝ] X'} {y : Y ≃L[ℝ] Y'}

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace G'] [CompleteSpace X'] in
theorem essentiallyComplexLinear_push (hb : EssentiallyComplexLinear B jx jg)
    (hx : ∀ v, x (jx v) = jx' (x v)) (hg : ∀ u, g (jg u) = jg' (g u)) :
    EssentiallyComplexLinear (push x g B) jx' jg' := by
  have hx' (v) : x.symm (jx' v) = jx (x.symm v) := by
    apply x.injective
    rw [hx, x.apply_symm_apply, x.apply_symm_apply]
  exact EssentiallyComplexLinear.comp (.of_comm hg) (hb.comp (.of_comm hx'))

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X'] [CompleteSpace Y'] in
theorem Iso.essentiallyComplex (hi : P.Iso P' x y g) (h : P.EssentiallyComplex jg jx jy)
    (hx : ∀ v, x (jx v) = jx' (x v)) (hy : ∀ w, y (jy w) = jy' (y w))
    (hg : ∀ u, g (jg u) = jg' (g u)) :
    P'.EssentiallyComplex jg' jx' jy' := by
  unfold EssentiallyComplex
  rw [eq_push hi.gauge, eq_push hi.eqn]
  exact ⟨essentiallyComplexLinear_push h.1 hg hx, essentiallyComplexLinear_push h.2 hx hy⟩

theorem Iso.map_essentiallyComplexOrientation (hi : P.Iso P' x y g) (hp : P.IsFredholm)
    (h : P.EssentiallyComplex jg jx jy)
    (hx : ∀ v, x (jx v) = jx' (x v)) (hy : ∀ w, y (jy w) = jy' (y w))
    (hg : ∀ u, g (jg u) = jg' (g u)) :
    P.isoTransport P' x y g (P.essentiallyComplexOrientation jg jx jy) = P'.essentiallyComplexOrientation jg' jx' jy' := by
  have hb := hp.admissible_complexGaugeFixing h.1
  apply (P'.viaRow (push x g (P.complexGaugeFixing jg jx))).injective
  rw [hi.isoTransport_viaRow hp hb (push_apply_apply _ _ _),
    via_essentiallyComplexOrientation hp h hb essentiallyComplexLinear_complexGaugeFixing,
    via_essentiallyComplexOrientation (hi.fredholm hp) (hi.essentiallyComplex h hx hy hg) (hi.admissible_push hb) (essentiallyComplexLinear_push essentiallyComplexLinear_complexGaugeFixing hx hg)]
  exact DetOrientation.map_essentiallyComplexOrientation (hp.augmentation_fredholm hb) (h.augment essentiallyComplexLinear_complexGaugeFixing) x.bijective
    (y.prodCongr g).bijective (fun v => Prod.ext (hi.eqn v) (push_apply_apply ..))
    hx (fun v => Prod.ext (hy v.1) (hg v.2))

end OperatorPair

end Yamabe.Gauge

end

end

end OAI
