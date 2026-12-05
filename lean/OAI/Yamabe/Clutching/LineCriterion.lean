module

public import OAI.Yamabe.Monopole.QuaternionAd
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.ContinuousMap.Compact
public import OAI.Yamabe.Clutching.EquatorialRetraction
public import OAI.Yamabe.Manifolds.Bundle.LineSubbundle
public import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-! A continuous real line field would nullify the unit quaternion clutch map.

For lines varying continuously in one parameter t over compact X, the
property of admitting a nullhomotopic Spin(3) frame is locally constant.
Indeed, given such a frame f at time t, its marked Z vector spans our
line. For a nearby time t', project that vector onto the new line; in f
coordinates, this gives the vector `adjust`. It is close to Z, uniformly
in x and the old frame. So we can correct the frame by a small rotor
`alignRotation`, providing the new frame.

Apply separately on the two sides of the clutch, contracting line fields
radially. Then the clutch map, modified within its homotopy class by these
two frames, must preserve the fixed line; in particular it misses a point
of the sphere Spin(3), hence is nullhomotopic.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Clutching.LineField

open Monopole
open Set Filter Topology
open scoped unitInterval Quaternion

public section

/-- A continuous field of unoriented lines in the imaginary quaternions. Local generators need
only be continuous at their own center. -/
@[expose] def Line {X : Type} [TopologicalSpace X] (L : X → Submodule ℝ ImaginaryQuaternion) : Prop :=
  ∀ x, ∃ u : X → ImaginaryQuaternion, ContinuousAt u x ∧ u x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, L y = ℝ ∙ u y

end

variable {X : Type} [TopologicalSpace X]

private theorem null_mul {f g : C(X, Sp1)} (hf : f.Nullhomotopic) (hg : g.Nullhomotopic) :
    (f * g).Nullhomotopic := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  let m : C(Sp1 × Sp1, Sp1) := ⟨_, continuous_fst.mul continuous_snd⟩
  exact ⟨a * b, (ContinuousMap.Homotopic.refl m).comp (ha.prodMk hb)⟩

private theorem null_inv {f : C(X, Sp1)} (hf : f.Nullhomotopic) :
    f⁻¹.Nullhomotopic :=
  hf.comp_right (⟨_, continuous_inv⟩ : C(Sp1, Sp1))

private theorem interpolate_ne {a b : Sp1} (h : a ≠ b) (t : I) :
    (1 - (t : ℝ)) • (a : ℍ) - (t : ℝ) • (b : ℍ) ≠ 0 := by
  intro hn
  rw [sub_eq_zero] at hn
  have he := congrArg norm hn
  rw [norm_smul, norm_smul, a.norm_coe, b.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at he
  rw [he] at hn
  have ht : (t : ℝ) ≠ 0 := by intro ht; rw [ht] at he; norm_num at he
  exact h (Sp1.ext (smul_right_injective ℍ ht hn))

private theorem null_of_avoids (f : C(X, Sp1)) (b : Sp1) (hb : ∀ x, f x ≠ b) :
    f.Nullhomotopic := by
  let w (p : I × X) := (1 - (p.1 : ℝ)) • (f p.2 : ℍ) - (p.1 : ℝ) • (b : ℍ)
  have cw : Continuous w := by unfold w; fun_prop
  have hw (p) : w p ≠ 0 := interpolate_ne (hb _) _
  refine ⟨-b, ⟨{
    toFun := Sp1.normalize ∘ w
    continuous_toFun := continuous_iff_continuousAt.mpr fun p =>
      (Sp1.continuousAt_normalize (hw p)).comp cw.continuousAt
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_
  }⟩⟩
  · change Sp1.normalize (w (0,x)) = f x
    apply Sp1.ext
    rw [Sp1.coe_normalize (hw _)]
    simp [w]
  · change Sp1.normalize (w (1,x)) = -b
    apply Sp1.ext
    rw [Sp1.coe_normalize (hw _)]
    simp [w]

private theorem continuous_starProjection {Y : Type} [TopologicalSpace Y]
    {L : Y → Submodule ℝ ImaginaryQuaternion} (hL : Line L) {f : X → Y} {v : X → ImaginaryQuaternion}
    (hf : Continuous f) (hv : Continuous v) :
    Continuous fun x => (L (f x)).starProjection (v x) := by
  rw [continuous_iff_continuousAt]; intro x
  obtain ⟨u, hc, hn, he⟩ := hL (f x)
  have hg : ContinuousAt (fun y => u (f y)) x := hc.comp hf.continuousAt
  refine (((hg.inner (𝕜 := ℝ) hv.continuousAt).div (hg.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).smul hg).congr ?_
  filter_upwards [hf.continuousAt.eventually he] with y hy
  rw [hy, Submodule.starProjection_singleton]
  rfl

open Monopole.ImaginaryQuaternion (Z)

private theorem normZ : ‖Z‖ = 1 := ImaginaryQuaternion.basis.norm_eq_one _
private theorem Z0 : Z ≠ 0 := norm_ne_zero_iff.mp (normZ ▸ one_ne_zero)
private theorem Zneg : Z ≠ -Z := by
  intro he
  have := congrArg (fun a : ImaginaryQuaternion => a 0) he
  norm_num [Z] at this

private theorem norm_cont {v : ImaginaryQuaternion} (hv : v ≠ 0) :
    ContinuousAt NormedSpace.normalize v :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

private def alignRotation (v : ImaginaryQuaternion) : Sp1 := Sp1.versor (NormedSpace.normalize v)

private def RegularRotation (v : ImaginaryQuaternion) : Prop :=
  ContinuousAt alignRotation v ∧ alignRotation v ≠ -1 ∧ Sp1.ad (alignRotation v) Z = NormedSpace.normalize v

private theorem eventually_regularRotation : ∀ᶠ v in 𝓝 Z, RegularRotation v := by
  have nZ := NormedSpace.normalize_eq_self_of_norm_eq_one normZ
  have neg : NormedSpace.normalize Z ≠ -Z := by rw [nZ]; exact Zneg
  have cont : ContinuousAt alignRotation Z := (Sp1.continuousAt_versor neg).comp (norm_cont Z0)
  have ne : alignRotation Z ≠ -1 := by
    rw [alignRotation, nZ, Sp1.versor_Z]
    intro h
    have := congrArg (fun q : Sp1 => (q : ℍ).re) h
    norm_num at this
  filter_upwards [eventually_ne_nhds Z0, (norm_cont Z0).eventually_ne neg,
    cont.eventually_ne ne] with v hv hneg hone
  exact ⟨(Sp1.continuousAt_versor hneg).comp (norm_cont hv), hone,
    Sp1.ad_versor_Z (NormedSpace.norm_normalize hv) hneg⟩

private def adjust (S : Submodule ℝ ImaginaryQuaternion) (q : Sp1) : ImaginaryQuaternion :=
  Sp1.ad (q⁻¹) (S.starProjection (Sp1.ad q Z))

private theorem adjust_eq {S : Submodule ℝ ImaginaryQuaternion} {q : Sp1} (h : Sp1.ad q Z ∈ S) :
    adjust S q = Z := by
  rw [adjust, Submodule.starProjection_eq_self_iff.mpr h, ← Sp1.ad_mul, inv_mul_cancel]
  exact Sp1.adL_one _

private theorem turn_adjust {S : Submodule ℝ ImaginaryQuaternion} {q : Sp1}
    (h : RegularRotation (adjust S q)) :
    Sp1.ad (q * alignRotation (adjust S q)) Z ∈ S := by
  rw [Sp1.ad_mul, h.2.2, NormedSpace.normalize, map_smul]
  apply S.smul_mem
  rw [adjust, ← Sp1.ad_mul, mul_inv_cancel, map_one]
  exact (S.orthogonalProjectionOnto _).2

private def adjustFamily {L : I × X → Submodule ℝ ImaginaryQuaternion} (hL : Line L) :
    C(I, C(X × Sp1, ImaginaryQuaternion)) :=
  ContinuousMap.curry {
    toFun := fun (t, x, q) => adjust (L (t, x)) q
    continuous_toFun :=
      Sp1.continuous_ad (continuous_snd.comp continuous_snd).inv
        (continuous_starProjection hL (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))
          (Sp1.continuous_ad (continuous_snd.comp continuous_snd) continuous_const))
  }

private def HasAligningFrame (L : I × X → Submodule ℝ ImaginaryQuaternion) (t : I) : Prop :=
  ∃ f : C(X, Sp1), f.Nullhomotopic ∧ ∀ x, Sp1.ad (f x) Z ∈ L (t, x)

private theorem hasAligningFrame_of_close [CompactSpace X]
    {L : I × X → Submodule ℝ ImaginaryQuaternion} (hL : Line L)
    {δ : ℝ} (hδ : Metric.ball Z δ ⊆ {v | RegularRotation v})
    {t t' : I} (hd : dist (adjustFamily hL t') (adjustFamily hL t) < δ)
    (ht : HasAligningFrame L t) : HasAligningFrame L t' := by
  obtain ⟨f, hf, hfZ⟩ := ht
  let v (x : X) := adjustFamily hL t' (x, f x)
  have cv : Continuous v :=
    (adjustFamily hL t').continuous.comp (continuous_id.prodMk f.continuous)
  have hv (x : X) : RegularRotation (v x) := by
    apply hδ
    rw [Metric.mem_ball]
    have he : adjustFamily hL t (x, f x) = Z := adjust_eq (hfZ x)
    rw [← he]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hd
  let g : C(X, Sp1) := ⟨alignRotation ∘ v, continuous_iff_continuousAt.mpr fun x =>
    (hv x).1.comp cv.continuousAt⟩
  exact ⟨f * g, null_mul hf (null_of_avoids _ _ (fun x => (hv x).2.1)),
    fun x => turn_adjust (hv x)⟩

private theorem hasAligningFrame_one [CompactSpace X] [Nonempty X]
    {L : I × X → Submodule ℝ ImaginaryQuaternion} (hL : Line L)
    (h₀ : ∀ x y, L (0, x) = L (0, y)) : HasAligningFrame L 1 := by
  have h : HasAligningFrame L 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨u, _, hn, hu⟩ := hL (0, x)
    obtain ⟨q, hq⟩ := Sp1.exists_ad_Z (NormedSpace.norm_normalize hn)
    refine ⟨.const _ q, ContinuousMap.nullhomotopic_of_constant q, ?_⟩
    intro y
    rw [ContinuousMap.const_apply, hq, h₀ y x, hu.self_of_nhds]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp eventually_regularRotation
  have hn (t : I) : ∀ᶠ t' in 𝓝 t, dist (adjustFamily hL t') (adjustFamily hL t) < δ :=
    (adjustFamily hL).continuous.continuousAt (Metric.ball_mem_nhds _ hδ)
  have cl : IsClopen {t | HasAligningFrame L t} :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht =>
        (hn t).mono fun t' hd ht' => ht (hasAligningFrame_of_close hL hsub
          (by rwa [dist_comm]) ht')),
      isOpen_iff_mem_nhds.mpr fun t ht => (hn t).mono fun _ hd => hasAligningFrame_of_close hL hsub hd ht⟩
  exact show 1 ∈ {t | HasAligningFrame L t} from cl.eq_univ ⟨0, h⟩ ▸ mem_univ _

private theorem line_eq {L : X → Submodule ℝ ImaginaryQuaternion} (hL : Line L)
    (x : X) (q : Sp1) (h : Sp1.ad q Z ∈ L x) : L x = ℝ ∙ Sp1.ad q Z := by
  obtain ⟨u, _, hn, hu⟩ := hL x
  exact eq_span_singleton_of_mem_of_finrank_eq_one
    (by rw [hu.self_of_nhds]; exact finrank_span_singleton hn) h
    ((Sp1.ad q).toLinearEquiv.map_ne_zero_iff.mpr Z0)

private theorem adX_ne (q : Sp1) : Sp1.ad q ImaginaryQuaternion.X ∉ ℝ ∙ Sp1.ad q Z := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  rw [← map_smul] at hr
  have := congrArg (fun a : ImaginaryQuaternion => a 1) ((Sp1.ad q).injective hr)
  simp [Z, ImaginaryQuaternion.X] at this

/-- Nullity test for a clutch map: if two varying families of unoriented
lines, both nullhomotopic from their respective centers, correspond at the
equator via the adjoint of the clutch map. -/
public theorem null_of_line {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (c : C(X, Sp1)) {L R : I × X → Submodule ℝ ImaginaryQuaternion}
    (hL : Line L) (hR : Line R)
    (L0 : ∀ x y, L (0, x) = L (0, y))
    (R0 : ∀ x y, R (0, x) = R (0, y))
    (hc : ∀ x v, v ∈ L (1, x) → Sp1.ad (c x) v ∈ R (1, x)) :
    c.Nullhomotopic := by
  obtain ⟨f, hf, hfZ⟩ := hasAligningFrame_one hL L0
  obtain ⟨g, hg, hgZ⟩ := hasAligningFrame_one hR R0
  have h : (g⁻¹ * (c * f)).Nullhomotopic := by
    obtain ⟨q, hq⟩ := Sp1.exists_ad_Z (v := ImaginaryQuaternion.X) (ImaginaryQuaternion.basis.norm_eq_one _)
    apply null_of_avoids _ q
    intro x hx
    rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply, ContinuousMap.mul_apply,
      inv_mul_eq_iff_eq_mul] at hx
    have hm := hc x _ (hfZ x)
    rw [← Sp1.ad_mul, hx, Sp1.ad_mul, hq, line_eq hR (1, x) (g x) (hgZ x)] at hm
    exact adX_ne (g x) hm
  simpa using null_mul (null_mul hg h) (null_inv hf)

end Yamabe.Clutching.LineField

end
end OAI

namespace OAI

/-! Projective sections and the adjoint clutch test. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

open Monopole
open scoped unitInterval

private abbrev Iso := ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion

variable {X : Type} [TopologicalSpace X] [Space X]
variable {V : VectorBundle X ImaginaryQuaternion} {l : X → Submodule ℝ ImaginaryQuaternion}

private def IsLine (V : VectorBundle X ImaginaryQuaternion)
    (l : X → Submodule ℝ ImaginaryQuaternion) : Prop :=
  ∀ x, ∃ s : X → ImaginaryQuaternion, s x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, V.SmoothSectionAt 0 s y ∧ l y = ℝ ∙ s y

private def inFrame (e : X → Iso) (l : X → Submodule ℝ ImaginaryQuaternion) (x : X) :
    Submodule ℝ ImaginaryQuaternion :=
  (l x).comap (e x).toLinearEquiv.toLinearMap

omit [TopologicalSpace X] [Space X] in
private theorem inFrame_eq (e : X → Iso) (x : X) (u : ImaginaryQuaternion) (hu : l x = ℝ ∙ u) :
    inFrame e l x = ℝ ∙ (e x).symm u := by
  ext v
  change (e x) v ∈ l x ↔ _
  rw [hu, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  refine exists_congr fun r => ?_
  conv_rhs => rw [← (e x).injective.eq_iff, map_smul, ContinuousLinearEquiv.apply_symm_apply]

private theorem extendLine (w : RadialChart X) (hl : IsLine V l)
    {s : Set X} (hs : IsOpen s) (hc : SmoothlyContractible s) (hm : ∀ q, w.equator q ∈ s)
    {e : X → Iso} (he : V.SmoothFrameOn ⊤ e s) :
    ∃ L : I × Sp1 → Submodule ℝ ImaginaryQuaternion,
      LineField.Line L ∧ (∀ q q', L (0,q) = L (0,q')) ∧
        ∀ q, L (1,q) = inFrame e l (w.equator q) := by
  obtain ⟨z, hz, h, hh, hms, h01⟩ := hc
  let j (p : I × Sp1) := h (p.1, w.equator p.2)
  have hj : Continuous j :=
    hh.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (w.equator_smooth.continuous.comp continuous_snd))
      (fun p => ⟨p.1.2, hm p.2⟩)
  have hjm (p) : j p ∈ s := hms ⟨p.1.2, hm p.2⟩
  refine ⟨inFrame e l ∘ j, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨u, un, hu⟩ := hl (j p)
    have hc := hu.self_of_nhds.1.coord ((he.smoothFrameAt (hs.mem_nhds (hjm p))).of_le le_top)
    exact ⟨_, hc.continuousAt.comp hj.continuousAt,
      (e (j p)).symm.map_ne_zero_iff.mpr un,
      (hj.continuousAt.eventually hu).mono fun _ hy => inFrame_eq _ _ _ hy.2⟩
  · exact fun q q' => congrArg (inFrame e l)
      ((h01 _ (hm q)).1.trans (h01 _ (hm q')).1.symm)
  · exact fun q => congrArg (inFrame e l) (h01 _ (hm q)).2

theorem lineTest [T1Space X] (w : RadialChart X)
    (c : C(Sp1, Sp1)) {f : Sp1 → ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion}
    (hp : w.Presents V f)
    (had : ∀ q v, f q v = Sp1.ad (c q) v)
    (hl : V.HasLineSubbundle) :
    c.Nullhomotopic := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨a,b,ha,hb,hab⟩ := hp
  obtain ⟨L,hL,L0,L1⟩ := extendLine w hl w.isOpen w.inside
    (fun q => (w.equator_mem q).1) ha
  obtain ⟨R,hR,R0,R1⟩ := extendLine w hl w.outOpen w.outside
    (fun q => (w.equator_mem q).2) hb
  refine LineField.null_of_line c hL hR L0 R0 ?_
  intro q v
  rw [L1, R1, ← had]
  change a _ v ∈ l _ → b _ (f q v) ∈ l _
  rw [hab _ (w.equator_mem q), Function.comp_apply, w.direction_equator]
  exact id

end Yamabe.Clutching.Classification

end

end

end OAI
