module

public import OAI.NumberTheory.Langlands.ProbWindow
public import OAI.NumberTheory.Langlands.Poles
public import OAI.NumberTheory.Langlands.GradingRoll
public import OAI.NumberTheory.Langlands.PassiveSmooth

/-!
# Passive reading

Reading rays of a BT probability limit into windows. Rendering
passive books via marker assemblies. For convenience in packages
dealing with many patches, render with a fallback to selecting one
path if patch not full; the static copy and split book rules are
thus unconditional.
-/

@[expose] public section
noncomputable section

open OAI.Logic.Langlands

namespace OAI.NumberTheory.Langlands.BTProb.Limit

open Langlands

open _root_.Filter
variable {I : Type} {U : UFrame I} {D : I → PosReal} {X : I → BTProb} {Y : BTProb}
variable (L : Limit U D X Y) (sm : SmoothingAPI.{0}) (w : PosReal)

/-- Read the ray in the limiting window. -/
def flag (r : ℝ → Y) : (L.win w).Flags :=
  L.winFlag w (rayFlag 0 w r)

/-- Read a split ray in the limiting window. -/
def flagData {R : Type*} (P : SplitRay R Y) : SplitData R (L.win w).Flags where
  pt a x := L.flag w (P.pt a x)
  rk := P.weight

include sm

lemma flagData_valid {R : Type*} [NonUnitalRing R] {P : SplitRay R Y} (h : P.Valid) :
    (L.flagData w P).Valid :=
  (h.smooth sm w).map (L.winFlag w)
    (fun _ _ _ => by rw [← L.winFlag_zero w, (L.isometry_winFlag w).dist_eq])
    (fun _ _ _ _ _ _ => (L.isometry_winFlag w).dist_eq _ _)

lemma vertical_flag {r : ℝ → Y} (hr : IsBTRay 0 r) :
    pairing ((windows U X).vertical (fun i => w * D i)) (L.flag w r) = 0 := by
  rw [flag, ← L.winFlag_vertical, L.pairing_winFlag, sm.pairing_vertical_rayFlag w hr]

lemma smth_flag {r : ℝ → Y} (hr : IsBTRay 0 r) {t} (ht : 0 ≤ t) :
    L.winFlag w (smth 0 w (r t)) =
      coneAdd (dilate w.val ((windows U X).vertical (fun i => w * D i)))
        (dilate t (L.flag w r)) := by
  rw [sm.smth_ray_eq w hr ht, (L.isometry_winFlag w).coneAdd (L.winFlag_zero w),
    L.winFlag_smth_zero sm, (L.isometry_winFlag w).dilate (L.winFlag_zero w)]
  rfl

/-- Internality criterion for readings (no representative micro rays required). -/
lemma internal_flag [U.CI] [CutRepAPI] {M : I → Type*} {r : (∀ i, M i) → ℝ → Y}
    (hr : ∀ p, IsBTRay 0 (r p))
    (h : ∀ t : ℝ, 0 ≤ t → PathInternal L.Strong (fun p => r p t)) :
    (L.win w).Internal (fun p => L.flag w (r p)) := by
  apply CutSeq.internal_of_approx
  intro ε hε
  have lim := tendsto_inv_atTop_zero.mul_const (dist (smth (0 : Y) w 0) 0)
  rw [zero_mul] at lim
  obtain ⟨t, ht, hlt⟩ := ((eventually_gt_atTop _).and
    (lim.eventually (gt_mem_nhds hε))).exists
  have hi : (L.win w).Internal (fun p => L.winFlag w (smth 0 w (r p t))) :=
    (h t ht.le).map (fun i x => dilate (D i).val⁻¹ (smth 0 (w * D i) x))
      (fun hx => L.rep_smth sm w hx)
  refine ⟨_, hi.dilate t⁻¹, fun p => ?_⟩
  rw [← (L.isometry_winFlag w).dilate (L.winFlag_zero w), flag,
    (L.isometry_winFlag w).dist_eq, sm.dist_rayFlag w (hr p) ht]
  exact hlt

lemma rep_flag [U.CI] [CutRepAPI] {r : ℝ → Y} (hr : IsBTRay 0 r)
    {s : ∀ i, ℝ → X i} (hs : ∀ᶠ i in U.f, IsBTRay 0 (s i))
    (h : ∀ t : ℝ, 0 ≤ t → L.Strong (fun i => s i (t * (D i).val)) (r t)) :
    (L.win w).Rep (fun i => rayFlag 0 (w * D i) (s i)) (L.flag w r) :=
  L.rep_rayFlag sm w hs hr h

end OAI.NumberTheory.Langlands.BTProb.Limit

namespace OAI.NumberTheory.Langlands.GradeSeq.Patch

variable {I : Type} {U : UFrame I}
variable {X Y : GradeSeq.{0,0} U} {H : X.Hom Y} {B : Batch.{0,0} U}
variable (P : Patch H B) (w : I → PosReal)

/-- Render passive flags in active flags. -/
def render (f : B.Path → (X.win w).Flags) : (Y.win w).Flags := by
  classical
  exact if P.Full w then P.assembleFlag w ((X.win w).roll B f)
    else H.copyFlag w (f (Classical.ofNonempty))

/-- The corresponding linear mean. -/
def observe : (B.Path → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact if P.Full w then B.mean
    else LinearMap.proj Classical.ofNonempty

variable {w}

lemma render_eq (h : P.Full w) (f) :
    P.render w f = P.assembleFlag w ((X.win w).roll B f) := by
  rw [render, ite_eq_left h]

lemma observe_eq (h : P.Full w) : P.observe w = B.mean := by rw [observe, ite_eq_left h]

variable (w)

lemma observe_add (f g) :
    P.observe w (fun s => f s + g s) = P.observe w f + P.observe w g :=
  map_add _ _ _

lemma observe_mul (a : ℝ) (f) : P.observe w (fun s => a * f s) = a * P.observe w f :=
  map_smul _ a f

lemma observe_const (a : ℝ) : P.observe w (fun _ => a) = a := by
  unfold observe
  split
  · exact B.mean_const a
  · rfl

lemma observe_mono {f g : B.Path → ℝ} (hf : U.RealInternal f) (hg : U.RealInternal g)
    (h : ∀ s, f s ≤ g s) : P.observe w f ≤ P.observe w g := by
  unfold observe
  split
  · exact B.mean_mono hf hg h
  · exact h _

variable [CutRepAPI] [U.CI]

lemma render_const (x) : P.render w (fun _ => x) = H.copyFlag w x := by
  unfold render
  split
  · rename_i h
    rw [CutSeq.roll_const, P.assembleFlag_repeat h]
  · rfl

lemma render_vertical : P.render w (fun _ => X.vertical w) = Y.vertical w := by
  rw [render_const, H.copyFlag_vertical]

variable {w}

lemma pairing_render {f g : B.Path → (X.win w).Flags} (hf : (X.win w).Internal f)
    (hg : (X.win w).Internal g) :
    pairing (P.render w f) (P.render w g) = P.observe w (fun s => pairing (f s) (g s)) := by
  by_cases h : P.Full w
  · rw [P.render_eq h, P.render_eq h, P.observe_eq h, P.pairing_assembleFlag h]
    exact (X.win w).pairing_roll B hf hg
  · simp only [render, observe, ite_eq_right h, H.pairing_copyFlag]
    rfl

lemma vertical_render {f : B.Path → (X.win w).Flags} (hf : (X.win w).Internal f)
    (h : ∀ s, pairing (X.vertical w) (f s) = 0) :
    pairing (Y.vertical w) (P.render w f) = 0 := by
  rw [← P.render_vertical, P.pairing_render (.const _) hf]
  simp only [h, observe_const]

lemma grades_render {v : I → PosReal} {D : WidthDiv U w v}
    (hw : P.Full w) (hv : P.Full v)
    {f : B.Path → (X.win w).Flags} {g : B.Path → (X.win v).Flags}
    (hf : (X.win w).Internal f) (hg : (X.win v).Internal g)
    (h : ∀ s, X.Grades D (f s) (g s)) :
    Y.Grades D (P.render w f) (P.render v g) := by
  rw [P.render_eq hw, P.render_eq hv]
  exact P.grades_roll hw hv hf hg h

variable {R : Type*}

/-- Render a path-indexed family of books by rendering the flags and
observing the ranks. -/
def renderData (w : I → PosReal) (d : B.Path → SplitData R (X.win w).Flags) :
    SplitData R (Y.win w).Flags where
  pt a x := P.render w (fun s => (d s).pt a x)
  rk x := P.observe w (fun s => (d s).rk x)

variable [NonUnitalRing R]

lemma renderData_valid {d : B.Path → SplitData R (X.win w).Flags}
    (hd : ∀ s, (d s).Valid)
    (hi : ∀ a, ∀ {x}, VReg x → (X.win w).Internal (fun s => (d s).pt a x)) :
    (P.renderData w d).Valid := by
  have hnorm (s a) {x} (hx : VReg x) : pairing ((d s).pt a x) ((d s).pt a x) = (d s).rk x := by
    rw [pairing_self, (hd s).norm a hx]
  have hr {x} (hx : VReg x) : U.RealInternal (fun s => (d s).rk x) := by
    simpa only [fun s => hnorm s .pos hx] using (hi .pos hx).pairing (hi .pos hx)
  constructor
  · intro a x hx
    simp only [renderData]
    rw [← pairing_self, P.pairing_render (hi a hx) (hi a hx)]
    simp only [fun s => hnorm s a hx]
  · intro p q hp hq h k
    simp only [renderData, fun s => (hd s).rk_add hp hq h k, observe_add]
  · intro x y h k
    simp only [renderData]
    rw [P.pairing_render (hi _ ⟨_, h⟩) (hi _ ⟨_, k⟩),
      ← observe_add, ← observe_mul, ← observe_add]
    simp only [fun s => (hd s).dual_pair h k, observe_const]
  · intro x y hx hy h
    simp only [renderData]
    rw [P.pairing_render (hi _ hx) (hi _ hy), ← P.observe_const w 0]
    exact P.observe_mono w (.const _) ((hi _ hx).pairing (hi _ hy))
      (fun s => (hd s).disj_pair hx hy h)
  · intro x y z hx hy hz h k
    simp only [renderData]
    rw [P.pairing_render (hi _ hx) (hi _ hy)]
    exact P.observe_mono w (hr hz) ((hi _ hx).pairing (hi _ hy))
      (fun s => (hd s).pos_le_pair hx hy hz h k)
  · intro x y z hx hy hz h k
    simp only [renderData]
    rw [P.pairing_render (hi _ hx) (hi _ hy)]
    exact P.observe_mono w (hr hz) ((hi _ hx).pairing (hi _ hy))
      (fun s => (hd s).neg_le_pair hx hy hz h k)

end OAI.NumberTheory.Langlands.GradeSeq.Patch
namespace OAI.NumberTheory.Langlands.BTProb.Limit

variable {I : Type} {U : UFrame I} {D : I → PosReal} {X : I → BTProb} {Y : BTProb}
variable (L : Limit U D X Y) (sm : SmoothingAPI.{0}) (w : PosReal)
variable [U.CI] [CutRepAPI] {Z : GradeSeq.{0,0} U}
variable {H : (windows U X).Hom Z} {B : Batch.{0,0} U} (P : GradeSeq.Patch H B)

include sm

lemma render_flagData_valid {R : Type*} [NonUnitalRing R] {r : B.Path → SplitRay R Y}
    (hr : ∀ p, (r p).Valid)
    (hi : ∀ a, ∀ {x t}, VReg x → 0 ≤ t → PathInternal L.Strong (fun p => (r p).pt a x t)) :
    (P.renderData (fun i => w * D i) (fun p => L.flagData w (r p))).Valid :=
  P.renderData_valid (fun p => L.flagData_valid sm w (hr p))
    (fun a _ hx => L.internal_flag sm w (fun p => (hr p).isBTRay a hx) (fun _ => hi a hx))

end OAI.NumberTheory.Langlands.BTProb.Limit
