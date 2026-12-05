module
public import OAI.Yamabe.Clutching.BundleGluing
public import OAI.Yamabe.TorusCap.NullHomotopy
public import OAI.Yamabe.Manifolds.Continuity
import OAI.Yamabe.Manifolds.Tube.Basic
import Mathlib.Topology.UrysohnsLemma

namespace OAI

/-!
# Filling respects and reflects equivalence

Generic version in terms of a smooth group homomorphism ρ with a continuous
section. Isomorphisms are continuous and project to the identity. On the
left side, the discrepancy at the seam, measured in tube frames, should be
nullhomotopic. On the whole space after gluing, it is the discrepancy over
the right side (measured in the chosen identifications with a trivial bundle)
that should be nullhomotopic. We glue continuous isomorphisms across the
seam by matching values, and extend null maps from seam to right side using
the tube.
-/

public section

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace Yamabe.Clutching.MarkedFillings.SeamGluing

open Yamabe.Manifolds Yamabe.TorusCap

set_option maxSynthPendingDepth 8
set_option autoImplicit false

variable {A B X Y G H : Type*}
  [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]

variable {g : Glue A B X Y}

/-! ## Extension of null maps -/

omit [Space G] [SmoothGroup G] in
private theorem extend_nil [CompactSpace Y] [T2Space B] [LocallyCompactSpace B]
    {t : Tube B Y} (ht : t.Regular)
    {f : Y → G} (hf : HomotopicToOne f) :
    ∃ k : B → G, HomotopicToOne k ∧ ∀ y, k (t.centralSlice y) = f y := by
  obtain ⟨F, hF, h0, h1⟩ := hf
  obtain ⟨K, _, hK, hi, hs⟩ := exists_compact_closed_between
    ht.compact_seam ht.isOpen t.seam_subset
  obtain ⟨u, hu, hu', hub⟩ := exists_continuous_zero_one_of_isCompact
    ht.compact_seam isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hi)
  let v : B → I := fun b => ⟨u b, hub b⟩
  have hv : Continuous v := u.continuous.subtype_mk _
  let N : I × B → G := fun p => F (max p.1 (v p.2), (t.inv p.2).2)
  have hi1 (s : I) : s ≤ 1 := unitInterval.le_one s
  have hN : Continuous N := by
    refine continuous_iff_continuousAt.mpr (fun p => ?_)
    by_cases hp : p.2 ∈ K
    · exact hF.continuousAt.comp ((continuous_fst.max
        (hv.comp continuous_snd)).continuousAt.prodMk
        (((ht.smoothAt_inv (hs hp)).continuousAt.comp continuousAt_snd).snd))
    · refine (continuousAt_const (y := (1 : G))).congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hp)] with q hq
      have he : v q.2 = 1 := Subtype.ext (hu' (fun h => hq (interior_subset h)))
      change 1 = F (max q.1 (v q.2), _)
      rw [he, max_eq_right (hi1 _), h1]
  refine ⟨fun b => N (0,b), ⟨N,hN,fun _ => rfl, fun b => ?_⟩, fun y => ?_⟩
  · change F (max 1 (v b), _) = _
    rw [max_eq_left (hi1 _), h1]
  · have he : v (t.centralSlice y) = 0 := Subtype.ext (hu (mem_range_self _))
    change F (max 0 (v (t.centralSlice y)), _) = _
    rw [he, max_self, t.inv_centralSlice, h0]

omit [SmoothGroup H] in
/-- If f is in the kernel, arrange the extension in the kernel too,
by composing with a continuous retraction. -/
private theorem extend_nil_over [CompactSpace Y] [T2Space B] [LocallyCompactSpace B]
    {t : Tube B Y} (ht : t.Regular)
    (ρ : G →G H) {rLift : H → G} (hc : Continuous rLift) (hrLift : ∀ z, ρ (rLift z) = z)
    {f : Y → G} (hf : HomotopicToOne f) (hr : ∀ y, ρ (f y) = 1) :
    ∃ k : B → G, HomotopicToOne k ∧ (∀ b, ρ (k b) = 1) ∧ ∀ y, k (t.centralSlice y) = f y := by
  obtain ⟨k, hk, hke⟩ := extend_nil ht hf
  let r : G → G := fun a => a * (rLift (ρ a))⁻¹ * rLift 1
  have hfix (a : G) (ha : ρ a = 1) : r a = a := by simp [r, ha]
  have hc' : Continuous r :=
    (continuous_id.mul (hc.comp ρ.smooth.continuous).inv).mul continuous_const
  refine ⟨r ∘ k, hk.map (g := fun _ a => r a) (hc'.comp continuous_snd)
    (fun _ => hfix 1 (map_one _)), ?_, fun y => ?_⟩
  · intro b; simp [r, hrLift]
  · rw [Function.comp_apply, hke, hfix _ (hr y)]

omit [Space Y] in
private theorem nil_conj {f a : Y → G} (hf : HomotopicToOne f) (ha : Continuous a) :
    HomotopicToOne (fun y => a y * f y * (a y)⁻¹) :=
  hf.map (g := fun y z => a y * z * (a y)⁻¹)
    (((ha.comp continuous_fst).mul continuous_snd).mul (ha.comp continuous_fst).inv)
    (by simp)

/-! ## Continuous gluing -/

omit [Group G] [SmoothGroup G] in
private theorem ev_within {f : X → G} {s : Set X} {x : X}
    (hs : IsClosed s) (hf : x ∈ s → SmoothWithin 0 f s x) :
    ∀ᶠ z in 𝓝 x, ContinuousWithinAt f s z := by
  have out (z : X) (hz : z ∉ s) : ContinuousWithinAt f s z := by
    unfold ContinuousWithinAt
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hs.closure_eq])]
    exact tendsto_bot
  by_cases hx : x ∈ s
  · filter_upwards [eventually_nhdsWithin_iff.mp ((hf hx).eventually)] with z hz
    by_cases h : z ∈ s
    · exact (hz h).continuousWithinAt
    · exact out _ h
  · filter_upwards [hs.isOpen_compl.mem_nhds hx] with z hz
    exact out _ hz

section

variable {EX EG : Type*} [Model X EX] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [Model G EG] [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [RegularModel X 0] [RegularModel G 0] [Unparameterized X] [Unparameterized G] [LocallyCompactSpace X]
include EX EG

omit [Group G] [SmoothGroup G] in
private theorem smoothAt_cover {f : X → G} {s t : Set X} {x : X}
    (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t = univ)
    (hl : x ∈ s → SmoothWithin 0 f s x) (hr : x ∈ t → SmoothWithin 0 f t x) :
    SmoothAt 0 f x := by
  apply smoothAt_zero_iff.mpr
  filter_upwards [ev_within hs hl, ev_within ht hr] with z hl hr
  rw [← continuousWithinAt_univ, ← hst]
  exact hl.union hr

omit [SmoothGroup G] in
private theorem smoothBundleMap_zero_glue (hg : g.Regular) {P Q : Bundle X G} {f : X → G}
    (hl : (P.pull g.left).SmoothBundleMap (Q.pull g.left) 0 (f ∘ g.left))
    (hr : (P.pull g.right).SmoothBundleMap (Q.pull g.right) 0 (f ∘ g.right)) :
    P.SmoothBundleMap Q 0 f := by
  have hL := ho_descend (s := univ) hl.smoothBundleMapOn (hg.smoothOn_left.of_le le_top) (mapsTo_univ ..)
    (fun _ h => g.left_leftInv h)
  have hR := ho_descend (s := univ) hr.smoothBundleMapOn (hg.smoothOn_right.of_le le_top) (mapsTo_univ ..)
    (fun _ h => g.right_rightInv h)
  intro x
  exact smoothAt_cover hg.closed_left hg.closed_right g.cover
    (fun h => (hL x h).smoothWithin) (fun h => (hR x h).smoothWithin)

end

/-! ## Comparing discrepancies -/

variable {P Q : BundleGluing A B X Y G} (hp : P.Compatible g) (hq : Q.Compatible g)
  (cap : P.right = Q.right) (triv : P.right.bundle = 1)

include hp triv in
omit [SmoothGroup G] in
private theorem cont_cap :
    Continuous (fun y => P.right.frame (0, y)) := by
  have h := hp.right.frame_mid
  rw [triv] at h
  exact (Bundle.smoothFrame_one.mp h).continuous

include hp hq cap in
omit [SmoothGroup G] in
/-- On the seam, isomorphisms of the sides agree (when transported to whole)
iff they have the same expression in tube frames. -/
private theorem compare (y : Y) (k w : G) :
    (Q.identifyLeft (g.leftTube.centralSlice y))⁻¹ * k * P.identifyLeft (g.leftTube.centralSlice y) =
      (Q.identifyRight (g.rightTube.centralSlice y))⁻¹ * w * P.identifyRight (g.rightTube.centralSlice y) ↔
    (Q.left.frame (0,y))⁻¹ * k * P.left.frame (0,y) =
      (P.right.frame (0,y))⁻¹ * w * P.right.frame (0,y) := by
  have he := hq.right_frame _ (g.rightTube.centralSlice_domain y)
  rw [← cap] at he
  -- Rewrite the second right frame value and the first one differently
  have hr :
      (P.right.frame (0,y))⁻¹ * w * P.right.frame (0,y) =
      (Q.identifyRight (g.rightTube.centralSlice y) * Q.whole.frame (0,y))⁻¹ * w * (P.identifyRight (g.rightTube.centralSlice y) * P.whole.frame (0,y)) := by
    simp only [Tube.centralSlice, he, hp.right_frame _ (g.rightTube.centralSlice_domain y)]
  rw [hr, ← hq.left_frame _ (g.leftTube.centralSlice_domain y), ← hp.left_frame _ (g.leftTube.centralSlice_domain y)]
  have calc_iff (a b c d e f : G) :
      a⁻¹ * k * b = c⁻¹ * w * d ↔
      (a * e)⁻¹ * k * (b * f) = (c * e)⁻¹ * w * (d * f) := by
    simp only [mul_inv_rev, mul_assoc, mul_right_inj]
    simp only [← mul_assoc, mul_left_inj]
  exact calc_iff ..

variable (ρ : G →G H) (hρ : P.push ρ = Q.push ρ)

include hp hq cap triv hρ

omit [SmoothGroup H] in
/-- From equivalence of marked whole bundles, get equivalence on the left. -/
theorem whole_left (hg : g.Regular) {f : X → G}
    (hf : P.whole.bundle.SmoothBundleMap Q.whole.bundle 0 f ∧ ∀ x, ρ (f x) = 1)
    (hn : HomotopicToOne (fun b => Q.identifyRight b * f (g.right b) * (P.identifyRight b)⁻¹)) :
    ∃ k, (P.left.bundle.SmoothBundleMap Q.left.bundle 0 k ∧ ∀ a, ρ (k a) = 1) ∧
      HomotopicToOne (fun y => (Q.left.frame (0,y))⁻¹ * k (g.leftTube.centralSlice y) * P.left.frame (0,y)) := by
  let k (a : A) := Q.identifyLeft a * f (g.left a) * (P.identifyLeft a)⁻¹
  let w (b : B) := Q.identifyRight b * f (g.right b) * (P.identifyRight b)⁻¹
  refine ⟨k, ⟨?_, fun a => ?_⟩, ?_⟩
  · exact ((hq.regular_left_map.of_le le_top).mul (hf.1.pull (hg.smooth_left.of_le le_top))).mul
      (hp.regular_left_map.of_le le_top).inv
  · have he : ρ (P.identifyLeft a) = ρ (Q.identifyLeft a) := congrFun (congrArg BundleGluing.identifyLeft hρ) a
    simp [k, hf.2, he]
  · apply (nil_conj (hn.comp hg.regular_rightTube.smooth_centralSlice.continuous) (cont_cap hp triv).inv).congr
    intro y
    simp only [Pi.inv_apply, inv_inv]
    refine ((compare hp hq cap y (k _) (w (g.rightTube.centralSlice y))).mp ?_).symm
    simp [k, w, mul_assoc, g.left_mid, g.right_mid]

variable [CompactSpace Y] [T2Space B] [LocallyCompactSpace B]

omit [SmoothGroup H] in
/-- Given an equivalence on the left, find a null cap automorphism whose
values on the seam agree with it after transporting both to whole. -/
private theorem choose_right (hg : g.Regular)
    {lift : H → G} (hc : Continuous lift) (hl : ∀ z, ρ (lift z) = z)
    {k : A → G} (hk : ∀ a, ρ (k a) = 1)
    (hn : HomotopicToOne (fun y => (Q.left.frame (0,y))⁻¹ * k (g.leftTube.centralSlice y) * P.left.frame (0,y))) :
    ∃ w : B → G, HomotopicToOne w ∧ (∀ b, ρ (w b) = 1) ∧
      ∀ y, (Q.identifyLeft (g.leftTube.centralSlice y))⁻¹ * k (g.leftTube.centralSlice y) * P.identifyLeft (g.leftTube.centralSlice y) =
        (Q.identifyRight (g.rightTube.centralSlice y))⁻¹ * w (g.rightTube.centralSlice y) * P.identifyRight (g.rightTube.centralSlice y) := by
  obtain ⟨w, hw, hwρ, hwe⟩ := extend_nil_over hg.regular_rightTube ρ hc hl
    (nil_conj hn (cont_cap hp triv)) (by
      intro y
      have he : ρ (P.left.frame (0,y)) = ρ (Q.left.frame (0,y)) :=
        congrFun (congrArg FramedBundle.frame (congrArg BundleGluing.left hρ)) _
      simp [he, hk])
  refine ⟨w, hw, hwρ, fun y => (compare hp hq cap _ _ _).mpr ?_⟩
  rw [hwe]
  simp [mul_assoc]

variable [LocallyCompactSpace X]
variable {EX EG EB : Type*} [Model X EX] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [Model G EG] [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [Model B EB] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [RegularModel X 0] [RegularModel G 0] [RegularModel B 0] [Unparameterized X] [Unparameterized G] [Unparameterized B]
include EX EG EB

omit [SmoothGroup H] in
/-- From equivalence on the left, get equivalence of marked whole bundles. -/
theorem left_whole (hg : g.Regular)
    {lift : H → G} (hc : Continuous lift) (hl : ∀ z, ρ (lift z) = z)
    {k : A → G} (hk : P.left.bundle.SmoothBundleMap Q.left.bundle 0 k ∧ ∀ a, ρ (k a) = 1)
    (hn : HomotopicToOne (fun y => (Q.left.frame (0,y))⁻¹ * k (g.leftTube.centralSlice y) * P.left.frame (0,y))) :
    ∃ f, (P.whole.bundle.SmoothBundleMap Q.whole.bundle 0 f ∧ ∀ x, ρ (f x) = 1) ∧
      HomotopicToOne (fun b => Q.identifyRight b * f (g.right b) * (P.identifyRight b)⁻¹) := by
  obtain ⟨w, hw, hwρ, hwe⟩ := choose_right hp hq cap triv ρ hρ hg hc hl hk.2 hn
  have hs : P.right.bundle.SmoothBundleMap Q.right.bundle 0 w := by
    rw [← cap, triv, Bundle.smoothBundleMap_one_left, Bundle.smoothFrame_one]
    exact smooth_zero_iff.mpr hw.continuous
  let k' (a : A) := (Q.identifyLeft a)⁻¹ * k a * P.identifyLeft a
  let w' (b : B) := (Q.identifyRight b)⁻¹ * w b * P.identifyRight b
  let f := g.join k' w'
  have fl (a) : f (g.left a) = k' a := g.join_left ..
  have fr (b) : f (g.right b) = w' b := g.join_right hwe b
  refine ⟨f, ⟨smoothBundleMap_zero_glue hg ?_ ?_, ?_⟩, hw.congr ?_⟩
  · rw [show f ∘ g.left = k' from funext fl]
    exact ((hq.regular_left_map.of_le le_top).inv.mul hk.1).mul (hp.regular_left_map.of_le le_top)
  · rw [show f ∘ g.right = w' from funext fr]
    exact ((hq.regular_right_map.of_le le_top).inv.mul hs).mul (hp.regular_right_map.of_le le_top)
  · intro x
    rcases g.cases x with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · have he : ρ (P.identifyLeft a) = ρ (Q.identifyLeft a) := congrFun (congrArg BundleGluing.identifyLeft hρ) a
      simp [fl, k', hk.2, he]
    · have he : ρ (P.identifyRight b) = ρ (Q.identifyRight b) := congrFun (congrArg BundleGluing.identifyRight hρ) b
      simp [fr, w', hwρ, he]
  · intro b
    simp [fr, w', mul_assoc]

end Yamabe.Clutching.MarkedFillings.SeamGluing

end

end

end OAI
