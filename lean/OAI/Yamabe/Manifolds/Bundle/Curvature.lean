module

public import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Lie.Bracket
import OAI.Yamabe.Manifolds.Alternating.Wedge
import OAI.Yamabe.Manifolds.Lie.Tangent
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.Lie.MatrixDerivative
import OAI.Yamabe.Manifolds.Lie.MaurerCartan
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.FormWedge

namespace OAI

/-!
# Curvature

We prove gauge covariance on the trivial bundle by direct computation:
expand d of the gauge-transformed connection by the product rule and
Maurer–Cartan, then combine with the quadratic term. This yields

* covariance in general by working in potentials (`curvatureWithin_gaugeWithin`),
* hence computation on any frame (`curvatureWithin_potentialWithin`),
* hence regularity (`SmoothConnectionWithin.curvatureWithin`).

We also compute naturality for pullback (`curvatureWithin_pullWithin`) and change of
structure group (`curvatureWithin_push`). We give the Taylor expansion (quadratic)
in the connection (`curvatureWithin_add`). See Forms for Bianchi.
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
variable {P Q : Bundle X G} {A B : Connection X G} {u g : X → G}
    {s : Set X} {x : X} {n : ℕ∞}

private theorem extTwo {a b : Alternating E V 2} (h : ∀ v w, a ![v, w] = b ![v, w]) : a = b := by
  ext v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  exact h ..

private theorem half_bracket (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (a : E →L[ℝ] Lie G) (v w : E) :
    ((2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (Alternating.of1 a) (Alternating.of1 a)) ![v, w] =
      Lie.ad G (a v) (a w) := by
  rw [ContinuousAlternatingMap.smul_apply, Alternating.wedge_one_one]
  change (2⁻¹ : ℝ) • (Lie.ad G (a v) (a w) - Lie.ad G (a w) (a v)) = _
  rw [Lie.ad_skew G (a w), sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem curvatureWithin_frame_apply (h : P.frame x x = 1) (v w : E) :
    P.curvatureWithin A s x ![v, w] =
      exteriorDerivativeWithin (fun y => Alternating.of1 (P.potentialWithin (P.frame x) A s y)) s x ![v, w] +
        Lie.ad G (A x v) (A x w) := by
  simp only [curvatureWithin, ContinuousAlternatingMap.add_apply, potentialWithin_frame_self h, half_bracket]

theorem one_curvatureWithin :
    (1 : Bundle X G).curvatureWithin A s x =
      exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x +
      (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (Alternating.of1 (A x)) (Alternating.of1 (A x)) := by
  simp only [curvatureWithin, show (1 : Bundle X G).frame x = 1 from rfl, one_potentialWithin_one]

theorem curvatureWithin_eq_one :
    P.curvatureWithin A s x = (1 : Bundle X G).curvatureWithin (P.potentialWithin (P.frame x) A s) s x := by
  rw [one_curvatureWithin]; rfl

variable [RegularModel X 2]

omit [RegularModel X 2] in
theorem one_curvatureWithin_apply (v w : E) :
    (1 : Bundle X G).curvatureWithin A s x ![v, w] =
      exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x ![v, w] + Lie.ad G (A x v) (A x w) := by
  rw [one_curvatureWithin, ContinuousAlternatingMap.add_apply, half_bracket]

omit [RegularModel X 2] in
@[simp] theorem curvatureWithin_zero_one :
    (1 : Bundle X G).curvatureWithin 0 s x = 0 := by
  rw [one_curvatureWithin]
  simp only [Pi.zero_apply, Alternating.of1_zero]
  rw [show exteriorDerivativeWithin (fun _ => (0 : Alternating E (Lie G) 1)) s x = _ from exteriorDerivativeWithin_zero s x]
  simp

theorem curvatureWithin_congr (hx : x ∈ s) (h : A =ᶠ[𝓝[s] x] B) :
    P.curvatureWithin A s x = P.curvatureWithin B s x := by
  simp only [curvatureWithin, potentialWithin_congr_right (h.eq_of_nhdsWithin hx)]
  congr 1
  exact exteriorDerivativeWithin_congr hx (h.mono fun y hy => congrArg _ (potentialWithin_congr_right hy))

theorem curvatureWithin_mono_of_mem_nhdsWithin {r : Set X}
    (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : s ∈ 𝓝[r] x)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) :
    P.curvatureWithin A r x = P.curvatureWithin A s x := by
  refine extTwo fun v w => ?_
  rw [curvatureWithin_frame_apply hP.self, curvatureWithin_frame_apply hP.self,
    ← exteriorDerivativeWithin_mono_uniqueDiffWithinLeaf (hr.uniqueDiffWithinLeaf hx) hrs (SmoothSectionWithin.alternatingTensors_of1 hA)]
  suffices heq : (fun y => Alternating.of1 (P.potentialWithin (P.frame x) A r y)) =ᶠ[𝓝[r] x]
      fun y => Alternating.of1 (P.potentialWithin (P.frame x) A s y) by rw [exteriorDerivativeWithin_congr hx heq]
  have hfr := hP.eventually_frame.filter_mono (nhdsWithin_le_of_mem hrs)
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr hrs, hfr] with y hy hyrs hfr
  rw [potentialWithin_mono_of_mem_nhdsWithin hy hr hs hyrs (hfr.of_le (by decide))]

theorem one_curvatureWithin_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hA : ((tangentBundle X).hom 1).SmoothSectionWithin 1 A s x) (hu : SmoothWithin 2 u s x) :
    (1 : Bundle X G).curvatureWithin ((1 : Bundle X G).gaugeWithin 1 u A s) s x =
      Alternating.map (Lie.Ad G (u x)).toContinuousLinearMap ((1 : Bundle X G).curvatureWithin A s x) := by
  let a : Form X (Lie G) 1 := fun y => Alternating.of1 (A y)
  let F := fun y => Lie.Ad G (u y)
  let f := fun y => (F y).toContinuousLinearMap
  let b := Lie.logDerivativeWithin u⁻¹ s
  have hu₁ := hu.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have hF : SmoothWithin 1 F s x := ((Lie.Ad G).smooth.of_le le_top).smoothAt.comp_smoothWithin hu₁
  have hf : SmoothWithin 1 f s x := hF.cle_coe
  have ha : (forms 1 1).SmoothSectionWithin 1 a s x := hA.alternatingTensors_of1
  have : RegularModel X (1 + 1) := inferInstanceAs (RegularModel X 2)
  have hu' : SmoothWithin 2 u⁻¹ s x := hu.ginv
  have hb : ((tangentBundle X).hom 1).SmoothSectionWithin 1 b s x := hu'.logDerivativeWithin (n := 1) hx hs
  have d (v : E) (z : Lie G) : diffWithin f s x v z = -Lie.ad G (b x v) (f x z) := by
    unfold b f
    rw [Lie.diffWithin_gl hx hs hF,
      show Lie.logDerivativeWithin u⁻¹ s x v = _ from Lie.logDerivativeWithin_inv_apply hx hs hu₁ v]
    unfold F
    rw [Lie.logDerivativeWithin_hom_apply (Lie.Ad G) hx hs hu₁]
    simp [Lie.dLie_Ad_eq_ad]
    exact Lie.Ad_ad G ..

  refine extTwo fun v w => ?_
  rw [one_curvatureWithin_apply, Alternating.map_apply, one_curvatureWithin_apply]
  simp only [one_gaugeWithin]
  change exteriorDerivativeWithin (fun y => Alternating.map (f y) (a y) + Alternating.of1 (b y)) s x ![v, w] +
    Lie.ad G (f x (A x v) + b x v) (f x (A x w) + b x w) =
    f x (exteriorDerivativeWithin a s x ![v, w] + Lie.ad G (A x v) (A x w))
  rw [exteriorDerivativeWithin_add hx hs (ha.alternatingTensors_map_one hf) hb.alternatingTensors_of1, exteriorDerivativeWithin_map hx hs hf ha,
      ContinuousAlternatingMap.add_apply, Lie.exteriorDerivativeWithin_logDerivativeWithin hx hs hu',
      Alternating.castDegree_rfl, ContinuousAlternatingMap.add_apply,
      Alternating.wedge_one_one, Alternating.map_apply]
  change _ + (diffWithin f s x v (A x w) - diffWithin f s x w (A x v))
      + -Lie.ad G (b x v) (b x w) + _ = _
  simp only [d, map_add, add_apply]
  rw [Lie.ad_skew G (b x w) (f x (A x v)),
    show f x (Lie.ad G (A x v) (A x w)) =
      Lie.ad G (f x (A x v)) (f x (A x w)) from Lie.Ad_ad G ..]
  abel

theorem curvatureWithin_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hQ : Q.RegularWithin 2 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) (hu : P.SmoothBundleMapWithin Q 2 u s x) :
    Q.curvatureWithin (P.gaugeWithin Q u A s) s x =
      Alternating.map (Lie.Ad G (u x)).toContinuousLinearMap (P.curvatureWithin A s x) := by
  have hPQ : SmoothWithin 2 ((Q.frame x)⁻¹ * u * P.frame x) s x := hu
  have heq : Q.potentialWithin (Q.frame x) (P.gaugeWithin Q u A s) s =ᶠ[𝓝[s] x]
      (1 : Bundle X G).gaugeWithin 1 ((Q.frame x)⁻¹ * u * P.frame x) (P.potentialWithin (P.frame x) A s) s := by
    have hle : 1 ≤ (2 : ℕ∞) := by decide
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hQ.eventually,
      hP.eventually_frame, hQ.eventually_frame, hu.eventually hP hQ]
      with y hy hp hq gp gq hu
    exact potentialWithin_gaugeWithin_change hy hs (hp.of_le hle) (hq.of_le hle)
      (hu.of_le hle) (gp.of_le hle) (gq.of_le hle) A
  rw [curvatureWithin_eq_one, curvatureWithin_congr hx heq, one_curvatureWithin_gaugeWithin hx hs hA hPQ, ← curvatureWithin_eq_one]
  simp [hP.self, hQ.self]

theorem curvatureWithin_potentialWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) (hg : P.SmoothFrameWithin 2 g s x) :
    (1 : Bundle X G).curvatureWithin (P.potentialWithin g A s) s x =
      Alternating.map ((Lie.Ad G (g x)).symm.toContinuousLinearMap) (P.curvatureWithin A s x) := by
  rw [potentialWithin, curvatureWithin_gaugeWithin hx hs hP regularWithin_one hA (u := g⁻¹) hg.smoothBundleMapWithin.inv,
    Pi.inv_apply, Lie.Ad_inv]

theorem curvatureWithin_push (ρ : G →G H) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) :
    (P.push ρ).curvatureWithin (Connection.push ρ A) s x =
      Alternating.map ρ.dLie (P.curvatureWithin A s x) := by
  have hfr : (P.push ρ).frame x x = 1 := by simp [hP.self]
  have heq : (fun y => Alternating.of1 ((P.push ρ).potentialWithin ((P.push ρ).frame x) (Connection.push ρ A) s y)) =ᶠ[𝓝[s] x]
      fun y => Alternating.map ρ.dLie (Alternating.of1 (P.potentialWithin (P.frame x) A s y)) := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame] with y hy hg
    rw [show (P.push ρ).frame x = ρ ∘ P.frame x by rfl, potentialWithin_push ρ hy hs (hg.of_le (by decide))]
    rfl
  refine extTwo fun v w => ?_
  rw [curvatureWithin_frame_apply hfr, exteriorDerivativeWithin_congr hx heq, exteriorDerivativeWithin_map_const hx hs (SmoothSectionWithin.alternatingTensors_of1 hA) ρ.dLie,
    Alternating.map_apply, Alternating.map_apply, curvatureWithin_frame_apply hP.self, map_add, ρ.dLie_ad]
  rfl

theorem curvatureWithin_add (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hB : ((tangentBundle X).hom P.ad).SmoothSectionWithin 1 B s x) :
    P.curvatureWithin (A + B) s x = P.curvatureWithin A s x +
      P.ad.covariantExteriorWithin (Connection.ad G A) (fun y => Alternating.of1 (B y)) s x +
      (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (Alternating.of1 (B x)) (Alternating.of1 (B x)) := by
  let a := P.potentialWithin (P.frame x) A s
  let b : Form X (Lie G) 1 :=
    fun y => Alternating.map (P.ad.frame x y).symm.toContinuousLinearMap (Alternating.of1 (B y))
  have hb : (forms 1 1).SmoothSectionWithin 1 b s x := hB.alternatingTensors_of1
  have heq : (fun y => Alternating.of1 (P.potentialWithin (P.frame x) (A + B) s y)) =
      fun y => Alternating.of1 (a y) + b y := by
    funext y
    rw [potentialWithin_add, Lie.Ad_inv]
    rfl
  refine extTwo fun v w => ?_
  rw [curvatureWithin_frame_apply hP.self, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, curvatureWithin_frame_apply hP.self,
    heq, exteriorDerivativeWithin_add hx hs (SmoothSectionWithin.alternatingTensors_of1 hA) hb, half_bracket, covariantExteriorWithin]
  simp only [ContinuousAlternatingMap.add_apply, Alternating.castDegree_rfl, Alternating.wedge_one_one, Pi.add_apply,
    add_apply, map_add]
  change _ = _ + (exteriorDerivativeWithin b s x ![v, w] +
    (Lie.ad G (A x v) (B x w) - Lie.ad G (A x w) (B x v))) + _
  rw [Lie.ad_skew G (A x w) (B x v)]
  abel

@[aos, jet]
theorem SmoothConnectionWithin.curvatureWithin (n : ℕ∞) [RegularModel X (n + 1 + 1)]
    (hA : P.SmoothConnectionWithin (n + 1) A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1 + 1) s x) :
    (P.ad.forms 2).SmoothSectionWithin n (P.curvatureWithin A s) s x := by
  have : RegularModel X (n + 1) := reg_of_le (show n + 1 ≤ n + 1 + 1 from le_self_add)
  have hp := hP.of_le (show 2 ≤ n + 1 + 1 from add_le_add_left (show 1 ≤ n + 1 from le_add_self) 1)
  have ha := SmoothSectionWithin.alternatingTensors_of1 hA
  have ha' := ha.of_le (show n ≤ n + 1 from le_self_add)
  have hc : (forms 1 2).SmoothSectionWithin n
      ((1 : Bundle X G).curvatureWithin (P.potentialWithin (P.frame x) A s) s) s x := by
    simp only [show (1 : Bundle X G).curvatureWithin (P.potentialWithin (P.frame x) A s) s =
      fun y => _ from funext fun _ => one_curvatureWithin]
    exact (ha.exteriorDerivativeWithin hx hs).add ((ha'.alternatingTensors_wedge_one ha' (smoothWithin_const (y := Lie.ad G))).const_smul _)
  have heq : (fun y => Alternating.map (P.ad.frame x y).symm.toContinuousLinearMap (P.curvatureWithin A s y)) =ᶠ[𝓝[s] x]
      (1 : Bundle X G).curvatureWithin (P.potentialWithin (P.frame x) A s) s := by
    filter_upwards [eventually_mem_nhdsWithin, hp.eventually, hp.eventually_frame,
      hA.eventually hs hP] with y hy hp g ha
    exact (curvatureWithin_potentialWithin hy hs hp (ha.of_le le_add_self) g).symm
  exact smoothSectionWithin_alternatingTensors_frame_iff.mpr (hc.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx))

variable [RegularModel Y 2] {f : Y → X} {y : Y} {t : Set Y}

theorem curvatureWithin_pullWithin' (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hP : P.RegularWithin 2 s (f y)) (hA : P.SmoothConnectionWithin 1 A s (f y)) :
    (P.pull f).curvatureWithin (Connection.pullWithin f t A) t y =
      pullFormWithin f t (P.curvatureWithin A s) y := by
  have hft : Tendsto f (𝓝[t] y) (𝓝[s] (f y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt, hm⟩
  have heq : (fun z => Alternating.of1
      ((P.pull f).potentialWithin ((P.pull f).frame y) (Connection.pullWithin f t A) t z)) =ᶠ[𝓝[t] y]
      pullFormWithin f t (fun z => Alternating.of1 (P.potentialWithin (P.frame (f y)) A s z)) := by
    have hle : 1 ≤ (2 : ℕ∞) := by decide
    filter_upwards [eventually_mem_nhdsWithin, hf.eventually,
      eventually_eventually_nhdsWithin.mpr hm,
      hft.eventually hP.eventually_frame] with z hz hf hm hfr
    exact congrArg Alternating.of1 (potentialWithin_pullWithin' hz ht hs (hf.of_le hle) hm (hfr.of_le hle) A)
  have hg : (P.pull f).frame y y = 1 := hP.self
  refine extTwo fun v w => ?_
  rw [curvatureWithin_frame_apply hg, exteriorDerivativeWithin_congr hy heq,
    exteriorDerivativeWithin_pullFormWithin' hy ht (SmoothSectionWithin.alternatingTensors_of1 hA) hf hm]
  simp only [pullFormWithin, Alternating.pull_apply]
  rw [show (fun i => diffWithin f t y (![v, w] i)) =
    ![diffWithin f t y v, diffWithin f t y w] by ext i; fin_cases i <;> rfl,
    curvatureWithin_frame_apply hP.self]
  rfl

theorem curvatureWithin_pullWithin (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f t y) (hm : MapsTo f t s)
    (hP : P.RegularWithin 2 s (f y)) (hA : P.SmoothConnectionWithin 1 A s (f y)) :
    (P.pull f).curvatureWithin (Connection.pullWithin f t A) t y =
      pullFormWithin f t (P.curvatureWithin A s) y := by
  exact curvatureWithin_pullWithin' hy ht hs hf
    (eventually_mem_nhdsWithin.mono fun _ hz => hm hz) hP hA

theorem curvatureWithin_congr_set {r : Set X} (h : s =ᶠ[𝓝 x] r) :
    P.curvatureWithin A s x = P.curvatureWithin A r x := by
  simp only [curvatureWithin, potentialWithin_congr_set h]
  rw [exteriorDerivativeWithin_congr_set h]
  congr 1
  refine exteriorDerivativeWithin_congr_insert ((h.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds).mono ?_)
  intro y hy
  exact congrArg Alternating.of1 (potentialWithin_congr_set hy)

theorem curvatureWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    P.curvatureWithin A s x = P.curvature A x :=
  curvatureWithin_congr_set (eventuallyEqSet_univ.mpr hs)

theorem curvature_pull (hf : Smooth 2 f)
    (hP : P.Regular 2) (hA : P.SmoothConnection 1 A) :
    (P.pull f).curvature (Connection.pull f A) = pullForm f (P.curvature A) :=
  funext fun y => curvatureWithin_pullWithin (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf y) (mapsTo_univ ..) (hP _) (hA _)

theorem curvature_push (ρ : G →G H) (hP : P.Regular 2) (hA : P.SmoothConnection 1 A) :
    (P.push ρ).curvature (Connection.push ρ A) =
      fun x => Alternating.map ρ.dLie (P.curvature A x) :=
  funext fun x => curvatureWithin_push ρ (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hA x)

theorem curvature_gauge
    (hP : P.Regular 2) (hQ : Q.Regular 2)
    (hA : P.SmoothConnection 1 A) (hu : P.SmoothBundleMap Q 2 u) :
    Q.curvature (P.gauge Q u A) =
      fun x => Alternating.map (Lie.Ad G (u x)).toContinuousLinearMap (P.curvature A x) :=
  funext fun x => curvatureWithin_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hQ x) (hA x) (hu x)

end Bundle
end Yamabe.Manifolds

end

end OAI
