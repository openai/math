module

public import OAI.Yamabe.Index.SymbolBlocks
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Elliptic.FredholmTheory
import OAI.Yamabe.Elliptic.FirstOrderBasic
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.ChartCalculus

/-!
# Invariance of the total index under a block isomorphism

The Sobolev operators induced by a matrix of local bundle maps intertwine the elliptic operators
modulo compact errors. An inverse matrix then identifies their total indices.
-/

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Index.Excision

open Manifolds Function Filter Topology
open scoped NormedInstances

venue X E4
venue Y E4

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
variable [CompactSpace X] [CompactSpace Y] [Boundaryless X] [Boundaryless Y]

open Sobolev Elliptic

namespace BundledSymbol

-- Fix a realizing operator and its associated Sobolev operator.

private def operator (s : BundledSymbol X V W) : (X → V) → X → W :=
  s.elliptic.exists_realizer_index.choose

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [CompactSpace X] [Boundaryless X] in
private theorem realizes_symbol (s : BundledSymbol X V W) : FirstOrder s.P s.Q s.operator s.σ :=
  s.elliptic.exists_realizer_index.choose_spec.1

private def sobolevOperator (s : BundledSymbol X V W) :
    s.P.SobolevSections 17 →L[ℝ] s.Q.SobolevSections 16 :=
  Elliptic.sobolevOperator 16 s.P s.Q s.operator

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem sobolevOperator_val (s : BundledSymbol X V W) (u) :
    (s.sobolevOperator u).val = s.operator u.val :=
  funext (s.realizes_symbol.sobolevOperator_apply s.elliptic.domainBundle_regular s.elliptic.rangeBundle_regular _)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem isFredholm (s : BundledSymbol X V W) : s.sobolevOperator.IsFredholm :=
  s.realizes_symbol.isFredholm s.elliptic.domainBundle_regular s.elliptic.rangeBundle_regular s.elliptic.bij _

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [CompactSpace X] [Boundaryless X] in
private theorem eq_index (s : BundledSymbol X V W) : s.index = s.sobolevOperator.index :=
  s.elliptic.exists_realizer_index.choose_spec.2

end BundledSymbol

-- Local abbreviation: Sobolev germ at a point.
private abbrev SobolevGerm (p : VectorBundle X V) (n : ℕ) (u : X → V) (x : X) : Prop :=
  p.MixedSection ⊤ n (fun _ : ℝ => u) 0 x

omit [Model X E4] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ V] [CompactSpace X] [Boundaryless X] in
private theorem sobolevGerm_congr {p : VectorBundle X V} {n : ℕ} [HighOrder n] {u v : X → V} {x : X}
    (hu : SobolevGerm p n u x) (he : u =ᶠ[𝓝 x] v) :
    SobolevGerm p n v x :=
  Bundle.MixedSection.congr hu
    ((show Tendsto Prod.snd (𝓝 ((0 : ℝ), x)) (𝓝 x) from continuousAt_snd).eventually he.symm)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [BorelSpace Y] [Boundaryless Y] in
private theorem sobolev_map
    {p : VectorBundle X V} {q : VectorBundle Y V} (hp : p.Regular ⊤) (hq : q.Regular ⊤)
    {f : Y → X} {a : Y → V →L[ℝ] V}
    (hmap : ∀ y,
      a =ᶠ[𝓝 y] 0 ∨
      (SmoothAt ⊤ f y ∧ Surjective (diff f y) ∧ ((p.pull f).hom q).SmoothSectionAt ⊤ a y))
    {n : ℕ} [HighOrder n]
    (u : p.SobolevSections n) :
    q.SobolevSection n (fun y => a y (u (f y))) := by
  apply (Bundle.sob_iff hq).mpr
  intro y
  rcases hmap y with hz | ⟨hf, hd, ha⟩
  · apply sobolevGerm_congr (u := 0) Bundle.MixedSectionWithin.zero
    filter_upwards [hz] with z hz
    rw [hz]
    rfl
  · have hu : SobolevGerm p n u.val (f y) := (Bundle.sob_iff hp).mp u.property _
    exact (Bundle.MixedSectionWithin.space (ha.of_le le_top)).clm_apply (Bundle.MixedSectionWithin.pull hu hf hd)

namespace SymbolMap.Valid

variable {s : BundledSymbol X V W} {t : BundledSymbol Y V W} {m : SymbolMap X Y V W}
  (h : m.Valid s t)
include h

private def left : s.P.SobolevSections 17 →L[ℝ] t.P.SobolevSections 17 :=
  HilbertSections.lift (fun y => m.left y ∘L HilbertSections.eval (m.baseMap y)) <|
    sobolev_map s.elliptic.domainBundle_regular t.elliptic.domainBundle_regular fun y => (h y).imp And.left
      (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)

omit [FiniteDimensional ℝ W] in
omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [BorelSpace Y] [Boundaryless Y] in
private theorem left_val (u) : (h.left u).val = m.mapDomainSection u.val := rfl

private def right : s.Q.SobolevSections 16 →L[ℝ] t.Q.SobolevSections 16 :=
  HilbertSections.lift (fun y => m.right y ∘L HilbertSections.eval (m.baseMap y)) <|
    sobolev_map s.elliptic.rangeBundle_regular t.elliptic.rangeBundle_regular fun y => (h y).imp And.right
      (fun h => ⟨h.1, h.2.1, h.2.2.2.1⟩)

omit [FiniteDimensional ℝ V] in
omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [BorelSpace Y] [Boundaryless Y] in
private theorem right_val (u) : (h.right u).val = m.mapCodomainSection u.val := rfl

/-! Cancellation of the principal terms. -/

open ContinuousLinearMap

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ W] [CompactSpace Y] [Boundaryless Y] in
private theorem intertwine (y : Y) (ξ : E4 →L[ℝ] ℝ) (v : V) :
    t.σ y (ξ ∘L diff m.baseMap y) (m.left y v) = m.right y (s.σ (m.baseMap y) ξ v) := by
  rcases h y with hz | ha
  · rw [hz.1.eq_of_nhds, hz.2.eq_of_nhds]
    exact t.realizes_symbol.sym_zero_right _ _
  · exact ha.2.2.2.2 ξ v

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ W] [CompactSpace Y] [Boundaryless Y] in
private theorem intertwine_symLift (y : Y) (d : E4 →L[ℝ] V) :
    symbolLift (t.σ y) (m.left y ∘L d ∘L diff m.baseMap y) =
      m.right y (symbolLift (s.σ (m.baseMap y)) d) := by
  induction d using rankOne_induction with
  | smulRight ξ v =>
    have he : m.left y ∘L ξ.smulRight v ∘L diff m.baseMap y =
        (ξ ∘L diff m.baseMap y).smulRight (m.left y v) := by
      ext z
      exact map_smul (m.left y) (ξ (diff m.baseMap y z)) v
    rw [he, t.realizes_symbol.symbolLift_apply, s.realizes_symbol.symbolLift_apply]
    exact h.intertwine ..
  | add a b ha hb =>
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      map_add, ha, hb, map_add, map_add]

-- The commutator for a single map entry preserves Sobolev order.
omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ W] [CompactSpace Y] [Boundaryless Y] in
private theorem commutator_sobolevGerm (y : Y)
    (u : s.P.SobolevSections 17) :
    SobolevGerm t.Q 17 (t.operator (m.mapDomainSection u.val) - m.mapCodomainSection (s.operator u.val)) y := by
  rcases h y with ⟨hz, hz'⟩ | ⟨hf, hd, ha, hb, -⟩
  · have hul : (0 : Y → V) =ᶠ[𝓝 y] m.mapDomainSection u.val := by
      filter_upwards [hz] with z hz
      unfold SymbolMap.mapDomainSection; rw [hz]; rfl
    apply sobolevGerm_congr (u := 0) Bundle.MixedSectionWithin.zero
    filter_upwards [hul.eventually_nhds, hz'] with z hul hz'
    rw [Pi.sub_apply, ← t.realizes_symbol.congr (u := 0) Bundle.smoothSectionAt_zero hul, t.realizes_symbol.zero, SymbolMap.mapCodomainSection, hz']
    exact (sub_self (0 : W)).symm
  -- Nontrivial case: write u = g v in a frame; viewed as a matrix of
  -- sections, g transfers to a smooth matrix a near y.
  let x := m.baseMap y
  let g (z : X) := (s.P.frame x z).toContinuousLinearMap
  let v (z : X) := (s.P.frame x z).symm (u z)
  let a (z : Y) := m.left z ∘L g (m.baseMap z)
  have hg : ((1 : VectorBundle X V).hom s.P).SmoothSectionAt ⊤ g x :=
    Bundle.smoothFrameAt_frame.smoothBundleMapAt.smoothSectionAt
  have hma : ((1 : VectorBundle Y V).hom t.P).SmoothSectionAt ⊤ a y := by
    refine ha.clm_comp ?_
    have := hg.pull hf
    rwa [← Bundle.hom_pull, Bundle.pull_one] at this
  have hv : SobolevGerm (1 : VectorBundle X V) 17 v x :=
    Bundle.MixedSectionWithin.trivial.mpr
      (Bundle.MixedSectionWithin.localFrame ((Bundle.sob_iff s.elliptic.domainBundle_regular).mp u.property x))
  have hv1 : SmoothAt 1 v x :=
    Bundle.smoothSectionAt_one.mp (Bundle.MixedSectionWithin.right hv (by decide))

  -- In the commutator the terms with derivatives of v cancel, leaving
  -- a difference of expressions without any loss of derivatives (use
  -- submersivity for Sobolev regularity under pullback by m.baseMap).
  let l (z : Y) := opMap t.operator a z (v (m.baseMap z))
  let r (z : X) := opMap s.operator g z (v z)
  have hl : SobolevGerm t.Q 17 l y := by
    apply (Bundle.MixedSectionWithin.space
      ((t.realizes_symbol.opMap_smooth t.elliptic.domainBundle_regular hma).of_le le_top)).clm_apply
    have := Bundle.MixedSectionWithin.pull hv hf hd
    rwa [Bundle.pull_one] at this
  have hr : SobolevGerm s.Q 17 r x :=
    (Bundle.MixedSectionWithin.space ((s.realizes_symbol.opMap_smooth s.elliptic.domainBundle_regular hg).of_le le_top)).clm_apply hv
  have hr' : SobolevGerm t.Q 17 (m.mapCodomainSection r) y :=
    (Bundle.MixedSectionWithin.space (hb.of_le le_top)).clm_apply (Bundle.MixedSectionWithin.pull hr hf hd)
  refine sobolevGerm_congr (u := l - m.mapCodomainSection r) (Bundle.MixedSectionWithin.sub hl hr') ?_
  have eu : u.val = fun z => g z (v z) :=
    funext fun z => ((s.P.frame x z).apply_symm_apply _).symm
  rw [eu]
  have hf' : Tendsto m.baseMap (𝓝 y) (𝓝 x) := hf.continuousAt
  filter_upwards [hf.eventually, hf'.eventually hv1.eventually,
      hf'.eventually (hg.eventually ((Bundle.regular_one.hom s.elliptic.domainBundle_regular) _)),
      hma.eventually ((Bundle.regular_one.hom t.elliptic.domainBundle_regular) _)]
    with z hfz hvz hgz haz
  have hz := hfz.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)

  have jump : symbolLift (t.σ z) (a z ∘L diff (v ∘ m.baseMap) z) =
      m.right z (symbolLift (s.σ (m.baseMap z)) (g (m.baseMap z) ∘L diff v (m.baseMap z))) := by
    rw [diff_comp hvz hz]
    exact h.intertwine_symLift z (g (m.baseMap z) ∘L diff v (m.baseMap z))
  change l z - m.right z (r (m.baseMap z)) =
    t.operator (fun z => a z ((v ∘ m.baseMap) z)) z -
      m.right z (s.operator (fun z => g z (v z)) (m.baseMap z))
  rw [s.realizes_symbol.leibniz_clm (hgz.of_le le_top) hvz,
      t.realizes_symbol.leibniz_clm (haz.of_le le_top) (hvz.comp hz),
      map_add, jump, add_sub_add_right_eq_sub]
  rfl

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
omit [MeasurableSpace Y] [BorelSpace Y] [Boundaryless Y] in
private theorem compact :
    IsCompactOperator (fun u => t.sobolevOperator (h.left u) - h.right (s.sobolevOperator u)) := by
  let K := t.sobolevOperator ∘L h.left - h.right ∘L s.sobolevOperator
  have hk (u) : t.Q.SobolevSection 17 (K u).val := by
    change t.Q.SobolevSection _ ((t.sobolevOperator (h.left u)).val - (h.right (s.sobolevOperator u)).val)
    rw [t.sobolevOperator_val, h.left_val, h.right_val, s.sobolevOperator_val]
    exact (Bundle.sob_iff t.elliptic.rangeBundle_regular).mpr (fun y => h.commutator_sobolevGerm y u)
  let A : s.P.SobolevSections 17 →L[ℝ] t.Q.SobolevSections 17 :=
    HilbertSections.lift (fun y => HilbertSections.eval y ∘L K) hk
  have e : t.Q.lower 17 16 ∘ A = K :=
    funext fun u => HilbertSections.val_injective (Bundle.lower_val t.elliptic.rangeBundle_regular (by decide) (A u))
  change IsCompactOperator K
  rw [← e]
  exact (Bundle.compact_lower t.elliptic.rangeBundle_regular (by decide)).comp_clm A

end SymbolMap.Valid

open ContinuousLinearMap

private theorem compact_pair {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F × G}
    (h1 : IsCompactOperator (fun u => (f u).1))
    (h2 : IsCompactOperator (fun u => (f u).2)) : IsCompactOperator f := by
  have he : (inl ℝ F G ∘ fun u => (f u).1) + (inr ℝ F G ∘ fun u => (f u).2) = f := by
    ext x <;> simp
  rw [← he]
  exact (h1.clm_comp (inl ℝ F G)).add (h2.clm_comp (inr ℝ F G))

namespace Block.Valid

private theorem compact_congr {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f g : E → F} (hf : IsCompactOperator f) (he : ∀ u, g u = f u) : IsCompactOperator g := by
  rw [funext he]
  exact hf

variable {s s' : BundledSymbol X V W} {t t' : BundledSymbol Y V W}
    {a b : Block X Y V W} (ha : a.Valid s t s' t') (hb : b.Valid s' t' s t)

include ha

private def left :
    s.P.SobolevSections 17 × t.P.SobolevSections 17 →L[ℝ] s'.P.SobolevSections 17 × t'.P.SobolevSections 17 :=
  (ha.xx.left.coprod ha.xy.left).prod (ha.yx.left.coprod ha.yy.left)

private def right :
    s.Q.SobolevSections 16 × t.Q.SobolevSections 16 →L[ℝ] s'.Q.SobolevSections 16 × t'.Q.SobolevSections 16 :=
  (ha.xx.right.coprod ha.xy.right).prod (ha.yx.right.coprod ha.yy.right)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Boundaryless X] [Boundaryless Y] in
private theorem compact :
    IsCompactOperator ⇑(s'.sobolevOperator.prodMap t'.sobolevOperator ∘L ha.left - ha.right ∘L s.sobolevOperator.prodMap t.sobolevOperator) := by
  let p := fst ℝ (s.P.SobolevSections 17) (t.P.SobolevSections 17)
  let q := snd ℝ (s.P.SobolevSections 17) (t.P.SobolevSections 17)
  apply compact_pair
  · apply compact_congr ((ha.xx.compact.comp_clm p).add (ha.xy.compact.comp_clm q))
    intro u
    change s'.sobolevOperator (ha.xx.left u.1 + ha.xy.left u.2) -
      (ha.xx.right (s.sobolevOperator u.1) + ha.xy.right (t.sobolevOperator u.2)) = _
    rw [map_add]
    exact add_sub_add_comm ..
  · apply compact_congr ((ha.yx.compact.comp_clm p).add (ha.yy.compact.comp_clm q))
    intro u
    change t'.sobolevOperator (ha.yx.left u.1 + ha.yy.left u.2) -
      (ha.yx.right (s.sobolevOperator u.1) + ha.yy.right (t.sobolevOperator u.2)) = _
    rw [map_add]
    exact add_sub_add_comm ..

omit [FiniteDimensional ℝ W] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Boundaryless X] [Boundaryless Y] in
private theorem left_inverse (h : LeftInverse b.left a.left) : LeftInverse hb.left ha.left :=
  fun u => by
    have e := h (u.1.val, u.2.val)
    exact Prod.ext (HilbertSections.val_injective (congrArg Prod.fst e))
      (HilbertSections.val_injective (congrArg Prod.snd e))

omit [FiniteDimensional ℝ V] in
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Boundaryless X] [Boundaryless Y] in
private theorem right_inverse (h : LeftInverse b.right a.right) : LeftInverse hb.right ha.right :=
  fun u => by
    have e := h (u.1.val, u.2.val)
    exact Prod.ext (HilbertSections.val_injective (congrArg Prod.fst e))
      (HilbertSections.val_injective (congrArg Prod.snd e))

end Block.Valid

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
/-- Invariance under invertible block map. The inverse hypotheses can
be checked on raw sections. -/
public theorem index_total_eq {s s' : BundledSymbol X V W} {t t' : BundledSymbol Y V W}
    {a b : Block X Y V W}
    (ha : a.Valid s t s' t') (hb : b.Valid s' t' s t)
    (hl : LeftInverse b.left a.left) (hl' : LeftInverse a.left b.left)
    (hr : LeftInverse b.right a.right) (hr' : LeftInverse a.right b.right) :
    s.index + t.index = s'.index + t'.index := by
  have bl : Bijective ha.left :=
    ⟨(ha.left_inverse hb hl).injective, (hb.left_inverse ha hl').surjective⟩
  have br : Bijective ha.right :=
    ⟨(ha.right_inverse hb hr).injective, (hb.right_inverse ha hr').surjective⟩
  have fl := isFredholm_of_bijective bl
  have fr := isFredholm_of_bijective br
  have f := s.isFredholm.prodMap t.isFredholm
  have f' := s'.isFredholm.prodMap t'.isFredholm
  have e := ((fr.comp f).index_eq_of_compact_sub ha.compact).symm
  rw [fr.index_comp f, f'.index_comp fl, index_of_bijective bl, index_of_bijective br,
    zero_add, add_zero, s.isFredholm.index_prodMap t.isFredholm, s'.isFredholm.index_prodMap t'.isFredholm] at e
  rw [s.eq_index, t.eq_index, s'.eq_index, t'.eq_index]
  exact e

end Yamabe.Index.Excision

end

end OAI
