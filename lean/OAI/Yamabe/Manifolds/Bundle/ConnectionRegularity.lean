module

public import OAI.Yamabe.Manifolds.SmoothVariants
public import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
public import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Lie.Tangent

namespace OAI

/-!
# Connection regularity

Tests in local frames (`smoothConnectionWithin_iff_smoothSectionWithin_potentialWithin`), propagation of regularity
(`SmoothConnectionWithin.eventually`), and preservation by gauge, pullback and change of
structure group. Regularity also transfers backwards if the morphism on
Lie algebras has a continuous linear left inverse (`smoothConnectionWithin_push_iff`).

The difference of two smooth connections is a smooth adjoint-valued
one-form, and adding a smooth one-form preserves smoothness.
See Exists for global existence of smooth connections.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Manifolds
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Bundle

variable {P Q : Bundle X G} {A B : Connection X G} {n m : ℕ∞} {s : Set X} {x : X}

theorem RegularWithin.ad (h : P.RegularWithin n s x) : P.ad.RegularWithin n s x :=
  h.push (Lie.Ad G)

theorem RegularAt.ad (h : P.RegularAt n x) : P.ad.RegularAt n x :=
  RegularWithin.ad h

theorem RegularOn.ad (h : P.RegularOn n s) : P.ad.RegularOn n s :=
  h.push (Lie.Ad G)

theorem Regular.ad (h : P.Regular n) : P.ad.Regular n :=
  h.push (Lie.Ad G)

@[aos]
theorem SmoothConnectionWithin.of_le (h : P.SmoothConnectionWithin n A s x) (hm : m ≤ n) :
    P.SmoothConnectionWithin m A s x :=
  SmoothSectionWithin.of_le h hm

theorem SmoothConnectionWithin.congr_of_eventuallyEq (hA : P.SmoothConnectionWithin n A s x)
    (hx : x ∈ s)
    (h : B =ᶠ[𝓝[s] x] A) : P.SmoothConnectionWithin n B s x := by
  apply SmoothSectionWithin.congr_of_eventuallyEq hA
  · filter_upwards [h] with z hz
    exact potentialWithin_congr_right hz
  · exact potentialWithin_congr_right (h.eq_of_nhdsWithin hx)

@[aos]
theorem smoothConnectionWithin_one_iff :
    (1 : Bundle X G).SmoothConnectionWithin n A s x ↔ ((tangentBundle X).hom 1).SmoothSectionWithin n A s x := by
  rw [SmoothConnectionWithin, show (1 : Bundle X G).frame x = 1 by rfl, one_potentialWithin_one]

@[aos, jet]
theorem smoothConnectionWithin_one_zero :
    (1 : Bundle X G).SmoothConnectionWithin n 0 s x :=
  smoothConnectionWithin_one_iff.mpr smoothSectionWithin_zero

private theorem smoothSectionWithin_adSub_iff :
    ((tangentBundle X).hom P.ad).SmoothSectionWithin n (A - B) s x ↔
      ((tangentBundle X).hom 1).SmoothSectionWithin n (P.potentialWithin (P.frame x) A s - P.potentialWithin (P.frame x) B s) s x := by
  unfold SmoothSectionWithin
  apply iff_of_eq
  congr 1
  funext y
  rw [Pi.sub_apply, Pi.sub_apply, potentialWithin_sub_potentialWithin, map_inv]
  rfl

/-- Connections form an affine space over adjoint-valued one-forms. -/
@[aos]
theorem SmoothConnectionWithin.sub (hA : P.SmoothConnectionWithin n A s x)
    (hB : P.SmoothConnectionWithin n B s x) :
    ((tangentBundle X).hom P.ad).SmoothSectionWithin n (A - B) s x :=
  smoothSectionWithin_adSub_iff.mpr (SmoothSectionWithin.sub hA hB)

@[aos]
theorem SmoothConnectionWithin.of_sub (hA : P.SmoothConnectionWithin n A s x)
    (h : ((tangentBundle X).hom P.ad).SmoothSectionWithin n (B - A) s x) :
    P.SmoothConnectionWithin n B s x := by
  simpa [SmoothConnectionWithin] using (smoothSectionWithin_adSub_iff.mp h).add hA

@[aos, jet]
theorem SmoothConnectionWithin.add (hA : P.SmoothConnectionWithin n A s x)
    (hB : ((tangentBundle X).hom P.ad).SmoothSectionWithin n B s x) :
    P.SmoothConnectionWithin n (A + B) s x :=
  hA.of_sub (by simpa using hB)

theorem SmoothConnectionWithin.mono_of_mem_nhdsWithin [RegularModel X 1]
    (hA : P.SmoothConnectionWithin n A s x)
    {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : s ∈ 𝓝[r] x)
    (hP : P.RegularWithin 1 s x) : P.SmoothConnectionWithin n A r x := by
  have heq : P.potentialWithin (P.frame x) A r =ᶠ[𝓝[r] x] P.potentialWithin (P.frame x) A s := by
    have hfr := hP.eventually_frame.filter_mono (nhdsWithin_le_of_mem hrs)
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_eventually_nhdsWithin.mpr hrs, hfr] with y hy hyrs hfr
    exact potentialWithin_mono_of_mem_nhdsWithin hy hr hs hyrs hfr
  exact (SmoothSectionWithin.mono_of_mem_nhdsWithin hA hrs).congr_of_eventuallyEq heq
    (heq.eq_of_nhdsWithin hx)

theorem SmoothConnectionWithin.mono [RegularModel X 1] (hA : P.SmoothConnectionWithin n A s x)
    {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s)
    (hP : P.RegularWithin 1 s x) : P.SmoothConnectionWithin n A r x :=
  hA.mono_of_mem_nhdsWithin hx hr hs
    (mem_of_superset self_mem_nhdsWithin hrs) hP

variable {g u v : X → G}

private theorem one_le_succ : 1 ≤ n + 1 := le_add_self

section
variable [RegularModel X 1] [RegularModel X (n + 1)]

omit [RegularModel X 1] in
private theorem smoothSectionWithin_one_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : SmoothWithin (n + 1) u s x) (hA : ((tangentBundle X).hom 1).SmoothSectionWithin n A s x) :
    ((tangentBundle X).hom 1).SmoothSectionWithin n ((1 : Bundle X G).gaugeWithin 1 u A s) s x := by
  rw [show (1 : Bundle X G).gaugeWithin 1 u A s =
    (fun y => (Lie.Ad G (u y)).toContinuousLinearMap ∘L A y) +
      Lie.logDerivativeWithin u⁻¹ s from funext fun _ => one_gaugeWithin]
  have hu' : ((1 : VectorBundle X (Lie G)).hom 1).SmoothSectionWithin n
      (fun y => (Lie.Ad G (u y)).toContinuousLinearMap) s x := by
    rw [hom_one_one, smoothSectionWithin_one]
    have := hu.of_le (show n ≤ n + 1 from le_self_add)
    exact (((Lie.Ad G).smooth.of_le le_top).smoothAt.comp_smoothWithin this).cle_coe
  exact (hu'.clm_comp hA).add (hu.ginv.logDerivativeWithin hx hs)

private theorem smoothSectionWithin_potentialWithin_change (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x)
    (hu : P.SmoothFrameWithin (n + 1) u s x) (hv : P.SmoothFrameWithin (n + 1) v s x)
    (hA : ((tangentBundle X).hom 1).SmoothSectionWithin n (P.potentialWithin u A s) s x) :
    ((tangentBundle X).hom 1).SmoothSectionWithin n (P.potentialWithin v A s) s x := by
  have heq : P.potentialWithin v A s =ᶠ[𝓝[s] x]
      (1 : Bundle X G).gaugeWithin 1 (v⁻¹ * u) (P.potentialWithin u A s) s := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hu.eventually hP,
      hv.eventually hP] with y hy hP hu hv
    exact potentialWithin_change hy hs (hP.of_le one_le_succ)
      (hu.of_le one_le_succ) (hv.of_le one_le_succ) A
  have huv : SmoothWithin (n + 1) (v⁻¹ * u) s x := hv.inv_mul hu
  exact (smoothSectionWithin_one_gaugeWithin hx hs huv hA).congr_of_eventuallyEq heq
    (heq.eq_of_nhdsWithin hx)

/-- Regularity criterion in an arbitrary regular gauge. -/
@[aos]
theorem smoothConnectionWithin_iff_smoothSectionWithin_potentialWithin (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin (n + 1) s x)
    (hg : P.SmoothFrameWithin (n + 1) g s x) :
    P.SmoothConnectionWithin n A s x ↔ ((tangentBundle X).hom 1).SmoothSectionWithin n (P.potentialWithin g A s) s x :=
  ⟨smoothSectionWithin_potentialWithin_change hx hs hP smoothFrameWithin_frame hg, smoothSectionWithin_potentialWithin_change hx hs hP hg smoothFrameWithin_frame⟩

@[aos, jet]
theorem SmoothConnectionWithin.potentialWithin (hA : P.SmoothConnectionWithin n A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x) (hg : P.SmoothFrameWithin (n + 1) g s x) :
    ((tangentBundle X).hom 1).SmoothSectionWithin n (P.potentialWithin g A s) s x :=
  (smoothConnectionWithin_iff_smoothSectionWithin_potentialWithin hx hs hP hg).mp hA

theorem SmoothConnectionWithin.eventually (hA : P.SmoothConnectionWithin n A s x)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothConnectionWithin n A s y := by
  have hG : ((tangentBundle X).hom 1 : VectorBundle X (E →L[ℝ] Lie G)).RegularWithin n s x :=
    (regular_tangentBundle X).regularWithin.hom regularWithin_one
  filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hP.eventually_frame,
    SmoothSectionWithin.eventually hA hG] with y hy hP hfr hA
  exact (smoothConnectionWithin_iff_smoothSectionWithin_potentialWithin hy hs hP hfr).mpr hA

@[aos, jet]
theorem SmoothConnectionWithin.gaugeWithin (hA : P.SmoothConnectionWithin n A s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x) (hQ : Q.RegularWithin (n + 1) s x)
    (hu : P.SmoothBundleMapWithin Q (n + 1) u s x) :
    Q.SmoothConnectionWithin n (P.gaugeWithin Q u A s) s x := by
  apply (smoothConnectionWithin_iff_smoothSectionWithin_potentialWithin hx hs hQ (hu.act smoothFrameWithin_frame)).mpr
  have heq : Q.potentialWithin (u * P.frame x) (P.gaugeWithin Q u A s) s
      =ᶠ[𝓝[s] x] P.potentialWithin (P.frame x) A s := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hQ.eventually,
      hu.eventually hP hQ, hP.eventually_frame] with y hy hP hQ hu hfr
    exact potentialWithin_gaugeWithin hy hs (hP.of_le one_le_succ) (hQ.of_le one_le_succ)
      (hu.of_le one_le_succ) (hfr.of_le one_le_succ) A
  exact SmoothSectionWithin.congr_of_eventuallyEq hA heq (heq.eq_of_nhdsWithin hx)

@[aos]
theorem smoothConnectionWithin_gaugeWithin_iff (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x) (hQ : Q.RegularWithin (n + 1) s x)
    (hu : P.SmoothBundleMapWithin Q (n + 1) u s x) :
    Q.SmoothConnectionWithin n (P.gaugeWithin Q u A s) s x ↔ P.SmoothConnectionWithin n A s x := by
  refine ⟨fun h => ?_, fun h => h.gaugeWithin hx hs hP hQ hu⟩
  apply (h.gaugeWithin hx hs hQ hP hu.inv).congr_of_eventuallyEq hx
  filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hQ.eventually,
    hu.eventually hP hQ] with y hy hP hQ hu
  exact (gaugeWithin_inv_gaugeWithin hy hs (hP.of_le one_le_succ) (hQ.of_le one_le_succ)
    (hu.of_le one_le_succ) A).symm

theorem RegularWithin.exists_smoothConnectionWithin (hP : P.RegularWithin (n + 1) s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    ∃ A, P.SmoothConnectionWithin n A s x :=
  ⟨_, smoothConnectionWithin_one_zero.gaugeWithin hx hs regularWithin_one hP smoothFrameWithin_frame.smoothBundleMapWithin⟩

end

@[aos, jet]
theorem SmoothConnectionWithin.push [RegularModel X 1] (hA : P.SmoothConnectionWithin n A s x)
    (ρ : G →G H)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    (P.push ρ).SmoothConnectionWithin n (Connection.push ρ A) s x := by
  have hρ : ((1 : VectorBundle X (Lie G)).hom 1).SmoothSectionWithin n (fun _ => ρ.dLie) s x := by
    rw [hom_one_one, smoothSectionWithin_one]
    exact smoothWithin_const
  have heq : (P.push ρ).potentialWithin (ρ ∘ P.frame x) (Connection.push ρ A) s
      =ᶠ[𝓝[s] x] Connection.push ρ (P.potentialWithin (P.frame x) A s) := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame] with y hy hfr
    exact potentialWithin_push ρ hy hs hfr A
  exact (hρ.clm_comp hA).congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx)

@[aos, jet]
theorem SmoothConnectionWithin.ad [RegularModel X 1] (hA : P.SmoothConnectionWithin n A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.ad.SmoothConnectionWithin n (Connection.ad G A) s x :=
  hA.push (Lie.Ad G) hx hs hP

section
variable [RegularModel X 1] [RegularModel X (n + 1)] [RegularModel Y 1] [RegularModel Y (n + 1)]
    {f : Y → X} {t : Set Y} {y : Y}

omit [RegularModel X 1] [RegularModel Y 1] in
theorem SmoothSectionWithin.connPullW {R : VectorBundle X V} {a : X → E →L[ℝ] V}
    (ha : ((tangentBundle X).hom R).SmoothSectionWithin n a s (f y))
    (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin (n + 1) f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s) :
    ((tangentBundle Y).hom (R.pull f)).SmoothSectionWithin n (Connection.pullWithin f t a) t y := by
  have ha' : (((tangentBundle X).pull f).hom (R.pull f)).SmoothSectionWithin n (a ∘ f) t y :=
    ha.pull' (hf.of_le le_self_add) hm
  exact ha'.clm_comp (hf.smoothSectionWithin_diffWithin le_rfl hy ht)

theorem SmoothConnectionWithin.pullWithin' (hA : P.SmoothConnectionWithin n A s (f y))
    (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n + 1) f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hP : P.RegularWithin 1 s (f y)) :
    (P.pull f).SmoothConnectionWithin n (Connection.pullWithin f t A) t y := by
  have hft : Tendsto f (𝓝[t] y) (𝓝[s] (f y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt, hm⟩
  have heq : (P.pull f).potentialWithin (P.frame (f y) ∘ f) (Connection.pullWithin f t A) t
      =ᶠ[𝓝[t] y] Connection.pullWithin f t (P.potentialWithin (P.frame (f y)) A s) := by
    filter_upwards [eventually_mem_nhdsWithin, hf.eventually,
      eventually_eventually_nhdsWithin.mpr hm,
      hft.eventually hP.eventually_frame] with z hz hf hm hfr
    exact potentialWithin_pullWithin' hz ht hs (hf.of_le one_le_succ) hm hfr A
  exact (SmoothSectionWithin.connPullW hA hy ht hf hm).congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hy)

@[aos]
theorem SmoothConnectionWithin.pullWithin (hA : P.SmoothConnectionWithin n A s (f y))
    (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n + 1) f t y) (hm : MapsTo f t s)
    (hP : P.RegularWithin 1 s (f y)) :
    (P.pull f).SmoothConnectionWithin n (Connection.pullWithin f t A) t y :=
  hA.pullWithin' hy ht hs hf (eventually_mem_nhdsWithin.mono fun _ hz => hm hz) hP

end

@[aos]
theorem smoothConnectionWithin_push_iff [RegularModel X 1] (ρ : G →G H)
    (hsplit : ∃ l : Lie H →L[ℝ] Lie G, Function.LeftInverse l ρ.dLie)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    (P.push ρ).SmoothConnectionWithin n (Connection.push ρ A) s x ↔ P.SmoothConnectionWithin n A s x := by
  refine ⟨?_, fun h => h.push ρ hx hs hP⟩
  rintro h
  obtain ⟨l, hl⟩ := hsplit
  have hL : ((1 : VectorBundle X (Lie H)).hom 1).SmoothSectionWithin n (fun _ => l) s x := by
    rw [hom_one_one, smoothSectionWithin_one]
    exact smoothWithin_const
  have heq : P.potentialWithin (P.frame x) A s =ᶠ[𝓝[s] x]
      fun y => l ∘L (P.push ρ).potentialWithin (ρ ∘ P.frame x) (Connection.push ρ A) s y := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame] with y hy hfr
    rw [potentialWithin_push ρ hy hs hfr]
    ext; exact (hl _).symm
  exact (hL.clm_comp h).congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx)

theorem SmoothConnectionOn.congr (hA : P.SmoothConnectionOn n A s) (h : EqOn B A s) :
    P.SmoothConnectionOn n B s :=
  fun x hx => (hA x hx).congr_of_eventuallyEq hx
    (eventually_mem_nhdsWithin.mono fun _ hy => h hy)

theorem SmoothConnectionAt.congr_of_eventuallyEq (hA : P.SmoothConnectionAt n A x)
    (h : B =ᶠ[𝓝 x] A) : P.SmoothConnectionAt n B x :=
  SmoothConnectionWithin.congr_of_eventuallyEq hA (mem_univ x) (h.filter_mono nhdsWithin_le_nhds)

theorem SmoothConnectionAt.eventually [RegularModel X 1] [RegularModel X (n + 1)]
    (hA : P.SmoothConnectionAt n A x)
    (hP : P.RegularAt (n + 1) x) :
    ∀ᶠ y in 𝓝 x, P.SmoothConnectionAt n A y := by
  simpa only [nhdsWithin_univ, SmoothConnectionAt] using SmoothConnectionWithin.eventually hA uniqueDiffOnLeaves_univ hP

variable [RegularModel X 1]

theorem SmoothConnectionAt.smoothConnectionWithin (hA : P.SmoothConnectionAt n A x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularAt 1 x) :
    P.SmoothConnectionWithin n A s x :=
  SmoothConnectionWithin.mono hA hx hs uniqueDiffOnLeaves_univ (subset_univ _) hP

theorem SmoothConnection.smoothConnectionOn (hA : P.SmoothConnection n A)
    (hs : UniqueDiffOnLeaves s) (hP : P.Regular 1) :
    P.SmoothConnectionOn n A s :=
  fun x hx => (hA x).smoothConnectionWithin hx hs (hP x)

theorem SmoothConnection.smoothConnectionWithin (hA : P.SmoothConnection n A)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.Regular 1) :
    P.SmoothConnectionWithin n A s x :=
  (hA x).smoothConnectionWithin hx hs (hP x)

theorem SmoothConnectionOn.mono (hA : P.SmoothConnectionOn n A s)
    {r : Set X} (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s) (hP : P.RegularOn 1 s) :
    P.SmoothConnectionOn n A r :=
  fun x hx => (hA x (hrs hx)).mono hx hr hs hrs (hP x (hrs hx))

private theorem SmoothConnectionWithin.congr_set_aux (hA : P.SmoothConnectionWithin n A s x)
    {r : Set X} (hr : r =ᶠ[𝓝 x] s) : P.SmoothConnectionWithin n A r x := by
  have h : s ∈ 𝓝[r] x := by
    filter_upwards [eventually_mem_nhdsWithin, hr.filter_mono nhdsWithin_le_nhds] with y hyr hy
    exact hy.mp hyr
  apply (SmoothSectionWithin.mono_of_mem_nhdsWithin hA h).congr_of_eventuallyEq
  · filter_upwards [hr.eventually_nhds.filter_mono nhdsWithin_le_nhds] with y hy
    exact potentialWithin_congr_set hy
  · exact potentialWithin_congr_set hr

theorem smoothConnectionWithin_congr_set {r : Set X} (h : s =ᶠ[𝓝 x] r) :
    P.SmoothConnectionWithin n A s x ↔ P.SmoothConnectionWithin n A r x :=
  ⟨fun ha => ha.congr_set_aux h.symm, fun ha => ha.congr_set_aux h⟩

theorem smoothConnectionWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    P.SmoothConnectionWithin n A s x ↔ P.SmoothConnectionAt n A x :=
  smoothConnectionWithin_congr_set (eventuallyEqSet_univ.mpr hs)

end Bundle
end Yamabe.Manifolds

end

end OAI
