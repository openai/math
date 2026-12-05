module

public import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Lie.Tangent
import OAI.Yamabe.Manifolds.BundleTangentRegularity
public import OAI.Yamabe.Manifolds.Bundle.FamilyTensors
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.Alternating.Wedge

namespace OAI

/-!
# Families of connections: gauge change and locality

Change of frame and gauge isomorphisms (also parameter-dependent).
Pullback by a fixed map. Locality of family regularity.
-/

public section
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {n m : ℕ∞} {s : Set X} {p : T} {x : X}

variable [RegularModel X ⊤] {P Q : Bundle X G}

variable {A : T → Connection X G} {u : T → X → G}

private theorem one_le_succ : 1 ≤ n+1 := by simp

omit [LieGroup G] in
private theorem goodProd (h : P.RegularWithin n s x) :
    (P.pull Prod.snd).RegularWithin n (Prod.snd ⁻¹' s) (p,x) :=
  h.pull smoothWithin_id.snd (fun _ h => h)

private theorem eventually_sliceGauge
    (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x)
    (hu : (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) n
      (fun z => u z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (p,x), P.SmoothBundleMapWithin Q n (u z.1) s z.2 := by
  filter_upwards [hu.eventually (goodProd hP) (goodProd hQ)] with z hz
  exact hz.pull (a := Prod.mk z.1) (y := z.2) (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)

/-- Gauge transformation by a family. -/
theorem ConnectionFamilyWithin.gaugeWithin (h : P.ConnectionFamilyWithin n A s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) (hQ : Q.RegularWithin ⊤ s x)
    (hu : (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) (n+1)
      (fun z => u z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    Q.ConnectionFamilyWithin n (fun t => P.gaugeWithin Q (u t) (A t) s) s p x := by
  let g := fun t => (Q.frame x)⁻¹ * u t * P.frame x
  have hg : SmoothWithin (n+1) (fun z => g z.1 z.2) (Prod.snd ⁻¹' s) (p,x) := hu
  have hAd : SmoothWithin n (fun z => (Lie.Ad G (g z.1 z.2)).toContinuousLinearMap)
      (Prod.snd ⁻¹' s) (p,x) :=
    (((Lie.Ad G).smooth.of_le le_top).comp_smoothWithin (hg.of_le (by simp))).cle_coe
  have hd : SmoothWithin n (fun z => Lie.logDerivativeWithin ((g z.1)⁻¹) s z.2 ∘L
      ((tangentBundle X).frame x z.2).toContinuousLinearMap) (Prod.snd ⁻¹' s) (p,x) := by
    have hset : Prod.snd ⁻¹' s = (univ : Set T) ×ˢ s := by ext; simp
    rw [hset] at hg ⊢
    exact hg.ginv.logDerivativeWithin_right ⟨trivial,hx⟩ hs
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr
    (((hAd.clm_comp h.coeff).add hd).congr_of_eventuallyEq_of_mem ?_ hx)
  have hP := hP.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have hQ := hQ.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have ht := tendsto_snd_famW p (s := s) (x := x)
  filter_upwards [eventually_mem_nhdsWithin,
      ht.eventually hP.eventually, ht.eventually hQ.eventually,
      ht.eventually hP.eventually_frame, ht.eventually hQ.eventually_frame,
      eventually_sliceGauge hP hQ (hu.of_le one_le_succ)]
    with z hz hP hQ hPf hQf hu
  exact connectionCoefficient_gaugeWithin (show z.2 ∈ s from hz) hs hP hQ hPf hQf hu _

/-- Gauge transformation also reflects family regularity. -/
theorem connectionFamilyWithin_gaugeWithin_iff
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) (hQ : Q.RegularWithin ⊤ s x)
    (hu : (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) (n+1)
      (fun z => u z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    Q.ConnectionFamilyWithin n (fun t => P.gaugeWithin Q (u t) (A t) s) s p x ↔
      P.ConnectionFamilyWithin n A s p x := by
  refine ⟨fun h => ?_, fun h => h.gaugeWithin hx hs hP hQ hu⟩
  refine (h.gaugeWithin (u := fun t => (u t)⁻¹) hx hs hQ hP hu.inv)
    |>.congr_of_eventuallyEq hx ?_
  have hP := hP.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have hQ := hQ.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have ht := tendsto_snd_famW p (s := s) (x := x)
  filter_upwards [eventually_mem_nhdsWithin,
      ht.eventually hP.eventually, ht.eventually hQ.eventually,
      eventually_sliceGauge hP hQ (hu.of_le one_le_succ)]
    with z hz hP hQ hu
  exact (gaugeWithin_inv_gaugeWithin (show z.2 ∈ s from hz) hs hP hQ hu _).symm

/-- Testing in a single regular potential. -/
theorem connectionFamilyWithin_iff_smoothSectionWithin_potentialWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x)
    {g : X → G} (hg : P.SmoothFrameWithin (n+1) g s x) :
    P.ConnectionFamilyWithin n A s p x ↔
      (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionWithin n
        (fun z => P.potentialWithin g (A z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) := by
  refine (connectionFamilyWithin_gaugeWithin_iff (u := fun _ => g⁻¹) (Q := 1) hx hs hP regularWithin_one ?_).symm.trans
    connectionFamilyWithin_one_iff
  exact hg.smoothBundleMapWithin.inv.pull smoothWithin_id.snd (fun _ h => h)

theorem ConnectionFamilyWithin.potentialWithin (h : P.ConnectionFamilyWithin n A s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x)
    {g : X → G} (hg : P.SmoothFrameWithin (n+1) g s x) :
    (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionWithin n
      (fun z => P.potentialWithin g (A z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) :=
  (connectionFamilyWithin_iff_smoothSectionWithin_potentialWithin hx hs hP hg).mp h

/-! ### Locality -/

private theorem goodProdTB :
    (((tangentBundle X).hom (1 : VectorBundle X (Lie G))).pull Prod.snd).RegularWithin n (Prod.snd ⁻¹' s) (p,x) :=
  (((regular_tangentBundle X) x).regularWithin.hom regularWithin_one).pull smoothWithin_id.snd (fun _ h => h)

theorem ConnectionFamilyWithin.eventually (h : P.ConnectionFamilyWithin n A s p x)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) :
    ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (p,x), P.ConnectionFamilyWithin n A s z.1 z.2 := by
  unfold ConnectionFamilyWithin at h
  have ht := tendsto_snd_famW p (s := s) (x := x)
  filter_upwards [eventually_mem_nhdsWithin,
      ht.eventually hP.eventually, ht.eventually hP.eventually_frame,
      h.eventually goodProdTB] with z hz hP hf h
  exact (connectionFamilyWithin_iff_smoothSectionWithin_potentialWithin (show z.2 ∈ s from hz) hs hP (hf.of_le le_top)).mpr h

theorem connectionFamilyWithin_of_eventually_forall_nat
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x)
    (h : ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (p,x), ∀ k : ℕ, ↑k ≤ n → P.ConnectionFamilyWithin k A s z.1 z.2) :
    P.ConnectionFamilyWithin n A s p x := by
  unfold ConnectionFamilyWithin
  rw [smoothSectionWithin_iff, smoothWithin_iff_of_mem (show (p,x) ∈ Prod.snd ⁻¹' s from hx)]
  have hb := (goodProdTB (p := p) (x := x) (s := s) (n := n) (G := G)).eventually_frame
  have ht := tendsto_snd_famW p (s := s) (x := x)
  filter_upwards [eventually_mem_nhdsWithin,
      ht.eventually hP.eventually, ht.eventually hP.eventually_frame, h, hb]
    with z hz hP hf h hb
  refine fits_iff_forall_nat.mpr fun k hk => ?_
  exact (((h k hk).potentialWithin (show z.2 ∈ s from hz) hs hP (hf.of_le le_top)).coord (hb.of_le hk)).fits

theorem connectionFamilyOn_top_iff_forall_nat (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn ⊤ s) :
    P.ConnectionFamilyOn ⊤ A s ↔ ∀ k : ℕ, P.ConnectionFamilyOn k A s := by
  refine ⟨fun h k p x hx => (h p x hx).of_le le_top, fun h p x hx => ?_⟩
  refine connectionFamilyWithin_of_eventually_forall_nat hx hs (hP x hx) ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz k _
  exact h k _ _ hz

omit [RegularModel X ⊤] in
private theorem connectionFamilyOn_univ_iff :
    P.ConnectionFamilyOn n A univ ↔ P.ConnectionFamily n A :=
  ⟨fun h p x => h p x trivial, fun h p x _ => h p x⟩

theorem connectionFamily_top_iff_forall_nat (hP : P.Regular ⊤) :
    P.ConnectionFamily ⊤ A ↔ ∀ k : ℕ, P.ConnectionFamily k A := by
  simp only [← connectionFamilyOn_univ_iff]
  exact connectionFamilyOn_top_iff_forall_nat uniqueDiffOnLeaves_univ (fun x _ => hP x)

/-! ### Pullback -/

variable {Y F : Type*} [TopologicalSpace Y] [Space Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F] [RegularModel Y ⊤]
  {t : Set Y} {y : Y} {f : Y → X}

/-- Pullback in coefficients. -/
theorem connectionCoefficient_pullWithin
    (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hP : P.RegularWithin 1 s (f y)) :
    ∀ᶠ z in 𝓝[t] y, ∀ a,
      (P.pull f).connectionCoefficient y (Connection.pullWithin f t a) t z =
        P.connectionCoefficient (f y) a s (f z) ∘L
          (((tangentBundle Y).hom ((tangentBundle X).pull f)).frame y z).symm (diffWithin f t z) := by
  have hg : Tendsto f (𝓝[t] y) (𝓝[s] (f y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt, hm⟩
  filter_upwards [eventually_mem_nhdsWithin, hf.eventually,
      eventually_eventually_nhdsWithin.mpr hm, hg.eventually hP.eventually_frame]
    with z hz hf hm hfr a
  unfold connectionCoefficient
  have : (P.pull f).frame y = P.frame (f y) ∘ f := rfl
  rw [this, potentialWithin_pullWithin' hz ht hs hf hm hfr]
  apply ContinuousLinearMap.ext
  intro v
  change _ = P.potentialWithin _ _ _ _
    ((tangentBundle X).frame (f y) (f z) (((tangentBundle X).frame (f y) (f z)).symm
      (diffWithin f t z ((tangentBundle Y).frame y z v))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem ConnectionFamilyWithin.pullWithin' (h : P.ConnectionFamilyWithin n A s p (f y))
    (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hP : P.RegularWithin 1 s (f y)) :
    (P.pull f).ConnectionFamilyWithin n (fun q => Connection.pullWithin f t (A q)) t p y := by
  have hc : SmoothWithin n (fun z => P.connectionCoefficient (f y) (A z.1) s (f z.2)) (Prod.snd ⁻¹' t) (p,y) :=
    h.coeff.comp' (f := fun z : T × Y => (z.1, f z.2)) (x := (p,y))
      (smoothWithin_id.fst.prodMk ((hf.of_le (by simp)).comp smoothWithin_id.snd (fun _ h => h)))
      ((tendsto_snd_famW p).eventually hm)
  have hd := hf.smoothSectionWithin_diffWithin (m := n) le_rfl hy ht
  unfold SmoothSectionWithin at hd
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr ?_
  refine (hc.clm_comp (hd.comp_of_eq smoothWithin_id.snd (fun _ h => h) rfl))
    |>.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [(tendsto_snd_famW p).eventually
      (connectionCoefficient_pullWithin ht hs (hf.of_le one_le_succ) hm hP)]
    with z hz using hz _

theorem ConnectionFamilyWithin.pullWithin (h : P.ConnectionFamilyWithin n A s p (f y))
    (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f t y) (hm : MapsTo f t s)
    (hP : P.RegularWithin 1 s (f y)) :
    (P.pull f).ConnectionFamilyWithin n (fun q => Connection.pullWithin f t (A q)) t p y :=
  h.pullWithin' hy ht hs hf (eventually_nhdsWithin_of_forall hm) hP

end Yamabe.Manifolds.Bundle

end
end OAI

namespace OAI

/-!
# Families of connections: curvature

Regularity is immediate from its formula in a fixed frame. The exterior
derivative term is calculated in the coordinates of the tangent frame.
-/

public section
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {n m : ℕ∞} {s : Set X} {p : T} {x : X}

variable [RegularModel X ⊤] {P : Bundle X G}

open ContinuousAlternatingMap

/-- Curvature in a fixed frame. -/
theorem curvatureWithin_connectionCoefficient {y : X} (hy : y ∈ s) (hs : UniqueDiffOnLeaves s)
    (hc : y ∈ chartSource x)
    (hP : P.RegularWithin 2 s y) (hf : P.SmoothFrameWithin 2 (P.frame x) s y)
    {A : Connection X G} (hA : P.SmoothConnectionWithin 1 A s y)
    (hα : SmoothWithin 1 (fun z => Alternating.of1 (P.connectionCoefficient x A s z)) s y) :
    let α := fun z => Alternating.of1 (P.connectionCoefficient x A s z)
    ((P.ad.forms 2).frame x y).symm (P.curvatureWithin A s y) =
      alternatizeUncurryFin
        (diffWithin α s y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap) +
      (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (α y) (α y) := by
  dsimp only
  change Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap
    (Alternating.map (Lie.Ad G (P.frame x y)).symm.toContinuousLinearMap (P.curvatureWithin A s y)) = _
  rw [← curvatureWithin_potentialWithin hy hs hP hA hf, one_curvatureWithin,
    Alternating.pull_add, Alternating.pull_smul, Alternating.pull_wedge]
  rw [exteriorDerivativeWithin_coord hy hs hc (α := fun z => Alternating.of1 (P.potentialWithin (P.frame x) A s z)) hα]
  rfl

/-- Curvature is smooth in families. -/
theorem ConnectionFamilyWithin.curvatureWithin (n : ℕ∞) {A : T → Connection X G}
    (h : P.ConnectionFamilyWithin (n+1) A s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) :
    ((P.ad.forms 2).pull Prod.snd).SmoothSectionWithin n
      (fun z => P.curvatureWithin (A z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) := by
  let α := fun t y => Alternating.of1 (P.connectionCoefficient x (A t) s y)
  have hα : SmoothWithin (n+1) (fun z => α z.1 z.2) (Prod.snd ⁻¹' s) (p,x) :=
    h.coeff.clm Alternating.equiv1.toLinearIsometry.toContinuousLinearMap
  have hd := (smoothWithin_diffWithin_right_famW hα hx hs).clm
    (alternatizeUncurryFinCLM ℝ E (Lie G))
  have hq := ((hα.clm (Alternating.wedgeL (Lie.ad G))).clm_apply hα).const_smul (2⁻¹ : ℝ)
  unfold SmoothSectionWithin
  refine (hd.add (hq.of_le (by simp))).congr_of_eventuallyEq_of_mem ?_ hx
  have ht := tendsto_snd_famW p (s := s) (x := x)
  have hc : ∀ᶠ y in 𝓝[s] x, y ∈ chartSource x :=
    mem_nhdsWithin_of_mem_nhds (chartSource_mem x)
  filter_upwards [eventually_mem_nhdsWithin, ht.eventually hc,
      ht.eventually hP.eventually, ht.eventually hP.eventually_frame,
      h.eventually hs hP, hα.eventually]
    with z hz hc hP hf h hα
  have h1 : 1 ≤ n+1 := by simp
  exact curvatureWithin_connectionCoefficient (show z.2 ∈ s from hz) hs hc (hP.of_le le_top) (hf.of_le le_top)
    (h.of_le h1).smoothConnectionWithin
    ((hα.of_le h1).comp (f := Prod.mk z.1) (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h))

end Yamabe.Manifolds.Bundle

end

end OAI
