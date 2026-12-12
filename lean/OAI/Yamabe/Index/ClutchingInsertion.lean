module

public import OAI.Yamabe.Index.InsertionData
public import OAI.Yamabe.RoundSphere.TopologicalSphere
import OAI.Yamabe.Manifolds.BundlePositiveCharts
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Orientation.Basic
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Monopole.QuaternionSmooth
import OAI.Yamabe.Monopole.ConfigurationSpin
import OAI.Yamabe.Clutching.ChargeNormalization
import OAI.Yamabe.Clutching.CanonicalBundle
import OAI.Yamabe.Manifolds.Bundle.Clutching
import OAI.Yamabe.RoundSphere.BundleClassification

/-!
# Local insertion of a prescribed charge

Lift the rotation bundle to a spin bundle, flatten the solder form near one point and insert a
clutching function with prescribed charge.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.Index

open Manifolds Monopole RoundSphere Clutching Fredholm
open Set Filter Topology
open scoped Yamabe.NormedInstances

venue X E4
variable [CompactSpace X] [Boundaryless X]
  {P : Bundle X SO4} {S : Bundle X Spin4} {θ : Solder X E4}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [CompactSpace X] in
/-- Small chart for a Spin frame, normalized at the center. -/
private theorem exists_normalizedChart (hS : S.Regular ⊤) (hθ : S.spinRot.SmoothSolder ⊤ θ) (x : X) :
    ∃ (e : E4 → X) (e' : X → E4), (∀ z, LocalInverseAt ⊤ e e' z) ∧
      S.SmoothFrameOn ⊤ (S.frame (e 0)) (range e) ∧
      (Orientation.rn 4).PreservesOrientation θ.orient e ∧
      ∀ v, θ (e 0) (diff e 0 v) = v := by
  obtain ⟨f, g, rfl, hsub, hinv, hpos⟩ :=
    hθ.orient.exists_pos_chart (LinearOrientation.coordinateOrientation 4) x _ (hS x).eventually_frame
  -- Normalize by a positive linear substitution.
  obtain ⟨L, hL⟩ := (hθ.isInvertible (f 0)).comp
    (show (diff f 0).IsInvertible from ⟨((hinv 0).of_le le_top).diffEquiv, rfl⟩)
  have hp : (LinearOrientation.coordinateOrientation 4).Pos (LinearOrientation.coordinateOrientation 4) (L : E4 →L[ℝ] E4) := by
    rw [hL]
    exact (θ.pos_orient (hθ.isInvertible _)).comp (hpos.apply 0)
  have hs : Smooth 1 f := fun z => (hinv z).smoothAt.of_le le_top
  have hl : Smooth 1 L.symm := fun _ => (LocalInverseAt.cle L.symm).smoothAt
  refine ⟨f ∘ L.symm, L ∘ g, fun z => (hinv _).comp (.cle _), ?_, ?_, ?_⟩
  · rw [Function.comp_apply, map_zero]
    rintro _ ⟨z, rfl⟩
    exact Bundle.SmoothFrameAt.smoothFrameWithin (hsub (mem_range_self (L.symm z)))
  · refine hpos.comp ?_ hs hl
    intro z _
    change (LinearOrientation.coordinateOrientation 4).Pos (LinearOrientation.coordinateOrientation 4) (diff L.symm z)
    rw [diff_selfModel, L.symm.fderiv]
    exact hp.symm
  · intro v
    rw [diff_comp (hs _) (hl _), Function.comp_apply, map_zero,
      diff_selfModel (f := L.symm), L.symm.fderiv]
    change (θ (f 0) ∘L diff f 0) (L.symm v) = _
    rw [← hL]
    exact L.apply_symm_apply v

private def InvertibleInterpolation (θ ψ : Solder X E4) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    ((1 - t) • (θ x).inverse + t • (ψ x).inverse).IsInvertible

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- Install any agreeing smooth germ by cutting off the change in the
*inverse* solder, within a small convex set of invertibles in a frame. -/
private theorem exists_localSolderReplacement [PreconnectedSpace X] (hθ : P.SmoothSolder ⊤ θ)
    (x : X) (φ : Solder X E4) (hx : θ x = φ x)
    (hφ : ∀ᶠ y in 𝓝 x, P.SmoothSolderAt ⊤ φ y) :
    ∃ ψ : Solder X E4, P.SmoothSolder ⊤ ψ ∧ ψ.orient = θ.orient ∧
      InvertibleInterpolation θ ψ ∧ ψ =ᶠ[𝓝 x] φ := by
  let V := (P.push SO4.gl).hom (tangentBundle X)
  let a y := (θ y).inverse
  let b y := (φ y).inverse
  have ha y : V.SmoothSectionAt ⊤ a y := (hθ y).smoothSectionWithin_inverse
  have hi y : (a y).IsInvertible := (hθ.isInvertible y).inverse
  have hb : V.SmoothSectionAt ⊤ b x := hφ.self_of_nhds.smoothSectionWithin_inverse

  -- Smallness in a frame.
  let e (y) := (V.frame x y).symm
  let c := e x (a x)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp <|
    isOpen_isInvertible.mem_nhds
      (show c.IsInvertible from Bundle.isInvertible_frame_hom_symm.mpr (hi x))
  let s := Metric.ball c r
  have hax : s ∈ 𝓝 (e x (a x)) := Metric.ball_mem_nhds _ hr
  have hbx : s ∈ 𝓝 (e x (b x)) := by
    rw [show b x = a x by simp [b, a, hx]]
    exact hax
  have h₁ : ∀ᶠ y in 𝓝 x, e y (a y) ∈ s := (ha x).smoothAt.continuousAt hax
  have h₂ : ∀ᶠ y in 𝓝 x, e y (b y) ∈ s := hb.smoothAt.continuousAt hbx
  obtain ⟨χ, hχ, hs, he, h01⟩ := HasSmoothBumps.bump (n := ⊤) (hφ.and (h₁.and h₂))
  let d y := (1 - χ y) • a y + χ y • b y

  -- Smooth blend with invertible interpolants.
  have hd y : V.SmoothSectionAt ⊤ d y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • a y + t • d y).IsInvertible := by
    by_cases h : y ∈ tsupport χ
    · obtain ⟨hy, ha', hb'⟩ := hs h
      have hb : V.SmoothSectionAt ⊤ b y := hy.smoothSectionWithin_inverse
      refine ⟨((ha y).smul (smoothAt_const.sub (hχ y))).add (hb.smul (hχ y)), ?_⟩
      intro t ht
      have hd' : e y (d y) ∈ s := by
        simp only [d, map_add, map_smul]
        exact convex_ball c r ha' hb' (sub_nonneg.mpr (h01 y).2) (h01 y).1 (sub_add_cancel ..)
      have ht' : e y ((1 - t) • a y + t • d y) ∈ s := by
        rw [map_add, map_smul, map_smul]
        exact convex_ball c r ha' hd' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
      exact Bundle.isInvertible_frame_hom_symm.mp (hr' ht')
    · have heq : d =ᶠ[𝓝 y] a := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z (hz : χ z = 0)
        simp [d, hz]
      refine ⟨(ha y).congr_of_eventuallyEq heq, fun t _ => ?_⟩
      rw [heq.eq_of_nhds, ← add_smul, sub_add_cancel, one_smul]
      exact hi y

  let ψ : Solder X E4 := fun y => (d y).inverse
  have hdi y : (d y).IsInvertible := by simpa using (hd y).2 1 ⟨zero_le_one, le_rfl⟩
  have hψ : P.SmoothSolder ⊤ ψ := fun y =>
    Solder.regularWithin_of_invertible ((hd y).1.clm_inverse (hdi y)) (hdi y).inverse
  have hloc : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [he, hφ] with y (hy : χ y = 1) hy'
    simpa [ψ, d, hy, b] using hy'.isInvertible.inverse_inverse
  refine ⟨ψ, hψ, hψ.orient.eq hθ.orient (x := x) ?_, ?_, hloc⟩
  · rw [ψ.orient_eq_iff, hloc.eq_of_nhds, ← hx]
    exact θ.cmap_orient x
  · intro t ht y
    unfold ψ
    rw [(hdi y).inverse_inverse]
    exact (hd y).2 t ht

variable {e : E4 → X} {e' : X → E4}

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- Install the standard solder, in this chart and frame. -/
private theorem exists_flatSolder [PreconnectedSpace X]
    (hS : S.Regular ⊤) (hθ : S.spinRot.SmoothSolder ⊤ θ)
    (hi : ∀ z, LocalInverseAt ⊤ e e' z) (hop : IsOpen (range e))
    (hf : S.SmoothFrameOn ⊤ (S.frame (e 0)) (range e))
    (h0 : ∀ v, θ (e 0) (diff e 0 v) = v) :
    ∃ ψ : Solder X E4, S.spinRot.SmoothSolder ⊤ ψ ∧ ψ.orient = θ.orient ∧
      InvertibleInterpolation θ ψ ∧
      ∀ᶠ z in 𝓝 0, ∀ v, ψ (e z) (diff e z v) =
        SpinGaugeGroup.rotRep (SpinGaugeGroup.spin (S.frame (e 0) (e z))) v := by
  let k y := Spin4.rot (S.frame (e 0) y)
  let φ := Solder.rotate k (diff e')
  have h1 (z) := (hi z).of_le (m := 1) le_top
  have hfl (z v) : φ (e z) (diff e z v) = SO4.gl (k (e z)) v :=
    congrArg (SO4.gl (k (e z))) ((h1 z).diff_left v)
  have heq : θ (e 0) = φ (e 0) := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (h1 0).diff_bijective.2 w
    rw [h0, hfl, show k (e 0) = 1 by simp [k, hS.self], map_one]
    rfl
  have hφ : ∀ᶠ y in 𝓝 (e 0), S.spinRot.SmoothSolderAt ⊤ φ y := by
    filter_upwards [hop.mem_nhds (mem_range_self _)]
    rintro _ ⟨z, rfl⟩
    have hv := (hi z).inv_smoothAt.smoothSectionAt_diff (m := ⊤) le_top
    rw [tangentBundle_self] at hv
    have hb : (1 : Bundle X SO4).SmoothSolderAt ⊤ (diff e') (e z) :=
      Solder.smoothSolderAt_one.mpr (Solder.regularWithin_of_invertible hv ⟨(h1 z).diffEquiv.symm, rfl⟩)
    exact hb.rotate
      (((hf.smoothFrameAt (hop.mem_nhds (mem_range_self z))).push Spin4.rot).smoothBundleMapAt)
  obtain ⟨ψ, hψ, ho, hb, he⟩ := exists_localSolderReplacement hθ _ φ heq hφ
  refine ⟨ψ, hψ, ho, hb, ?_⟩
  filter_upwards [(hi 0).smoothAt.continuousAt.eventually he] with z hz v
  rw [hz, hfl]
  change SO4.gl (k (e z)) v = SO4.gl (SpinGaugeGroup.rot (SpinGaugeGroup.spin (S.frame (e 0) (e z)))) v
  rw [SpinGaugeGroup.rot_spin]

/-- Insert the standard clutches and read off their charges. -/
private theorem exists_clutchedBundle (hi : ∀ z, LocalInverseAt ⊤ e e' z) (hop : IsOpen (range e))
    (o : Orientation X) (ho : o.Regular) (hp : (Orientation.rn 4).PreservesOrientation o e) :
    ∃ (R : (Fin 3 → ℤ) → Bundle X GaugeGroup) (u : (Fin 3 → ℤ) → X → GaugeGroup),
      R 0 = 1 ∧
      ∀ k,
        (R k).Regular ⊤ ∧
        charge o ((R k).push AdjointGaugeGroup.proj) = ofTriple k ∧
        (R k).SmoothFrameOn ⊤ (fun _ => 1) (range e) ∧
        (R k).SmoothBundleMapOn 1 ⊤ (u k) {e 0}ᶜ ∧
        ∀ z, u k (e z) = GaugeGroup.proj (clutchLift k (unitQuaternion z)) := by
  let u k y := GaugeGroup.proj (clutchLift k (unitQuaternion (e' y)))
  let R k := Bundle.clutch (range e) (u k)
  refine ⟨R, u, ?_, ?_⟩
  · have hu y : u 0 y = 1 := by
      have : clutchLift 0 (unitQuaternion (e' y)) = 1 := CoveringGaugeGroup.ext (by simp [clutchLift]) (by simp [clutchLift])
      unfold u
      rw [this, map_one]
    apply Bundle.ext
    funext x y
    simp [R, Bundle.clutch, hu]
  intro k
  have hei : Function.LeftInverse e' e := fun z => (hi z).eq
  have he' : SmoothOn ⊤ e' (range e) := by rintro _ ⟨z, rfl⟩; exact (hi z).inv_smoothAt.smoothWithin
  have hc : range e ∪ {e 0}ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : y = e 0
    · exact Or.inl ⟨0, h.symm⟩
    · exact Or.inr h
  have ht : IsOpen ({e 0}ᶜ : Set X) := isOpen_compl_singleton
  have hu : SmoothOn ⊤ (u k) (range e ∩ {e 0}ᶜ) := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    have hn : e' (e z) ≠ 0 := by rw [hei]; exact fun h => hz (congrArg e h)
    have hh : SmoothAt ⊤ unitQuaternion (e' (e z)) :=
      Sp1.sa_iff_coe.mpr (.of_contDiffOn contDiffOn_coe_unitQuaternion (isOpen_compl_singleton.mem_nhds hn))
    exact ((GaugeGroup.proj.smooth _).comp ((sm_clutchLift k _).comp (hh.comp (hi z).inv_smoothAt))).smoothWithin
  have hg := Bundle.clutch_regular hop ht hc hu
  have hl := Bundle.clutch_left (k := ⊤) (s := range e) (u := u k)
  have hr := Bundle.clutch_right hop ht hu
  have hue z : u k (e z) = GaugeGroup.proj (clutchLift k (unitQuaternion z)) := by unfold u; rw [hei]
  refine ⟨hg, ?_, hl, by simpa using hr.smoothBundleMapOn.inv, hue⟩
  apply charge_of_clutch _ _ ho (hg.push AdjointGaugeGroup.proj) e e' hei (fun z => (hi z).smoothAt) he' hop hp
    _ _ (hr.push AdjointGaugeGroup.proj) (hl.push AdjointGaugeGroup.proj)
  intro z _
  change AdjointGaugeGroup.proj 1 = AdjointGaugeGroup.proj (u k (e z))⁻¹ * AdjointGaugeGroup.proj (GaugeGroup.proj (clutchLift k (unitQuaternion z)))
  rw [hue, map_one, map_inv, inv_mul_cancel]

/-- Existence of clutching insertions with prescribed rotation data and solder
up to a deformation suitable for index invariance. -/
public theorem exists_clutchingInsertion (ht : TopologicalSphere X) (hP : P.Regular ⊤)
    (hθ : P.SmoothSolder ⊤ θ) :
    ∃ p : ClutchingInsertion X, p.P = P ∧ p.θ.orient = θ.orient ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        ((1 - t) • (θ x).inverse + t • (p.θ x).inverse).IsInvertible := by
  have := ht.nontrivial
  have := ht.simplyConnected
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨S, hS, rfl⟩ := ht.exists_spin hθ.orient hP
  obtain ⟨e, e', hi, hf, hp, h0⟩ := exists_normalizedChart hS hθ x
  have hop : IsOpen (range e) := by
    rw [← image_univ]
    exact LocalHomeomorphismAt.isOpen_image isOpen_univ fun z _ => (hi z).localHomeomorphismAt
  obtain ⟨ψ, hψ, ho, hb, hn⟩ := exists_flatSolder hS hθ hi hop hf h0
  obtain ⟨R, u, hR0, hR⟩ := exists_clutchedBundle hi hop _ hθ.orient hp
  refine ⟨{
    P := S.spinRot
    θ := ψ
    B k := S.spinCombine (R k)
    solder := hψ
    regular k y := (hS y).spinCombine ((hR k).1 y)
    rotationBundle_eq k := Bundle.rotationBundle_spinCombine ..
    charge k := by rw [ho, Bundle.adjointGaugeBundle_spinCombine]; exact (hR k).2.1
    zero_charge_bundle := ⟨S, hS, by rw [hR0, Bundle.spinCombine_one]⟩
    e := e
    e' := e'
    f := SpinGaugeGroup.spin ∘ S.frame (e 0)
    g k := SpinGaugeGroup.gauge ∘ u k
    chart_inverse := hi
    frame k y hy := by
      simpa only [SpinGaugeGroup.proj_inl, Function.comp_def] using
        (Bundle.smoothFrameWithin_spinCombine (hf y hy)).mpr ((hR k).2.2.1 y hy)
    gauge k := by
      rw [hR0, Bundle.spinGaugeOn_iff]
      exact (hR k).2.2.2.1
    transition k z _ := by
      simp only [Function.comp_apply, (hR k).2.2.2.2]
      exact (SpinGaugeGroup.commute _ _).eq.symm
    flat_near_center := hn
  }, rfl, ho, hb⟩

end Yamabe.Index

end OAI
