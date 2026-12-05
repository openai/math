module
public import OAI.Yamabe.Clutching.BundleGluing
import OAI.Yamabe.Manifolds.Bundle.StrictProjection

namespace OAI

/-!
# Bundle gluing over fixed background data

The structure group G comes with a smooth homomorphism onto H
and a smooth section (for some of the statements it would suffice
that the section be smooth near the identity).
We show how to glue over an existing gluing diagram for H-bundles.
-/

public section
noncomputable section
open Set Filter Topology

namespace Yamabe.Clutching.MarkedFillings.SeamGluing

open Yamabe.Manifolds

variable {A B X Y G H : Type*}
  [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]

/-- Projection having a smooth section through the identity. -/
structure ExtendedFrame (ρ : G →G H) (σ : H → G) : Prop where
  proj : ∀ h, ρ (σ h) = h
  one : σ 1 = 1
  sm : Smooth ⊤ σ

variable {g : Glue A B X Y} {ρ : G →G H} {σ : H → G}

omit [TopologicalSpace Y] [Space Y] [TopologicalSpace A] [Space A] [SmoothGroup G] [SmoothGroup H]
    in
/-- Choose compatible raw identification on a side. -/
private theorem choose_identification (hs : ExtendedFrame ρ σ)
    {t : Tube A Y} {f F : ℝ × Y → G} {r : A → H}
    (hr : ∀ z ∈ t.domain, r (t z) * ρ (F z) = ρ (f z)) :
    ∃ u : A → G, ρ ∘ u = r ∧ ∀ z ∈ t.domain, u (t z) * F z = f z := by
  classical
  let u (a : A) :=
    if a ∈ t.range then f (t.inv a) * (F (t.inv a))⁻¹ else σ (r a)
  have hu (z) (hz : z ∈ t.domain) : u (t z) = f z * (F z)⁻¹ := by
    simp [u, t.mapsTo hz, t.inv_embedding hz]
  refine ⟨u, ?_, fun z hz => by rw [hu z hz, inv_mul_cancel_right]⟩
  funext a
  change ρ (u a) = r a
  by_cases ha : a ∈ t.range
  · rcases ha with ⟨z,hz,rfl⟩
    rw [hu z hz, map_mul, map_inv, ← hr z hz, mul_inv_cancel_right]
  · simp [u, ha, hs.proj]

/-- Correct a frame upstairs to project to the desired frame downstairs.
At points already projecting correctly there is no change. -/
theorem correct_frame (hs : ExtendedFrame ρ σ)
    {W : Bundle X G} {Q : Bundle X H} (hW : W.push ρ = Q)
    {f : X → G} {q : X → H} {t : Set X} (hf : W.SmoothFrameOn ⊤ f t) (hq : Q.SmoothFrameOn ⊤ q t) :
    ∃ f', W.SmoothFrameOn ⊤ f' t ∧ ρ ∘ f' = q ∧ ∀ x, ρ (f x) = q x → f' x = f x := by
  subst Q
  let d (x : X) := (ρ (f x))⁻¹ * q x
  have hd : SmoothOn ⊤ d t := (hf.push ρ).inv_mul hq
  refine ⟨fun x => f x * σ (d x), hf.mul (hs.sm.comp_smoothOn hd), ?_, ?_⟩
  · funext x
    simp [d, hs.proj]
  · intro x hx
    simp [d, hx, hs.one]

variable {L : FramedBundle A Y G} {R : FramedBundle B Y G}
  {Q : BundleGluing A B X Y H}

/-- Given compatible sides, glue over the background. -/
theorem exists_glue_over (hg : g.Regular) (hs : ExtendedFrame ρ σ)
    (hQ : Q.Compatible g)
    (hL : L.Compatible g.leftTube) (hR : R.Compatible g.rightTube)
    (hleft : L.push ρ = Q.left) (hright : R.push ρ = Q.right) :
    ∃ P : BundleGluing A B X Y G, P.Compatible g ∧ P.push ρ = Q ∧ P.left = L ∧ P.right = R := by
  -- Lift the tube frame and choose compatible identification maps.
  let F := σ ∘ Q.whole.frame
  have hF (z) : ρ (F z) = Q.whole.frame z := hs.proj _
  have hu (z) (hz : z ∈ g.leftTube.domain) :
      Q.identifyLeft (g.leftTube z) * ρ (F z) = ρ (L.frame z) := by
    rw [hF, hQ.left_frame z hz, ← hleft]
    rfl
  have hv (z) (hz : z ∈ g.rightTube.domain) :
      Q.identifyRight (g.rightTube z) * ρ (F z) = ρ (R.frame z) := by
    rw [hF, hQ.right_frame z hz, ← hright]
    rfl
  obtain ⟨u,hu_proj,hu⟩ := choose_identification hs hu
  obtain ⟨v,hv_proj,hv⟩ := choose_identification hs hv
  -- First glue freely. After projection, the resulting bundle W
  -- is identified via the identity with our background bundle.
  obtain ⟨W,hW⟩ := exists_whole hg hL hR hu hv
  have eq (V : Bundle X G) :
      (BundleGluing.mk L R ⟨V,F⟩ u v).push ρ =
      BundleGluing.mk Q.left Q.right ⟨V.push ρ, Q.whole.frame⟩ Q.identifyLeft Q.identifyRight :=
    BundleGluing.ext hleft hright (FramedBundle.ext rfl (funext hF)) hu_proj hv_proj
  have hid : (W.push ρ).SmoothBundleMap Q.whole.bundle ⊤ (ρ ∘ (fun _ => (1 : G))) := by
    have h := hW.push ρ
    rw [eq W] at h
    simpa [Function.comp_def] using whole_unique hg h hQ
  -- Refit W to obtain strict projection.
  let V := W.refit ρ σ Q.whole.bundle (fun _ => 1)
  refine ⟨⟨L,R,⟨V,F⟩,u,v⟩, ?_, ?_, rfl, rfl⟩
  · have hV : V.Regular ⊤ :=
      hW.whole.regular_bundle.refit hQ.whole.regular_bundle hid hs.one (hs.sm _)
    have hw : W.SmoothBundleMap V ⊤ (fun _ => 1) :=
      hid.refit hW.whole.regular_bundle hQ.whole.regular_bundle (hs.sm _)
    exact rebase_one_ok hg hW hV hw
  · have hproj : V.push ρ = Q.whole.bundle := W.push_refit ρ σ _ _ hs.proj
    rw [eq V, hproj]

/-- Given whole and right side (and identification), lift the left side. -/
theorem exists_glue_over_of_right (hg : g.Regular) (hs : ExtendedFrame ρ σ) (hQ : Q.Compatible g)
    (hR : R.Compatible g.rightTube) (hright : R.push ρ = Q.right)
    {W : FramedBundle X Y G} (hW : W.Compatible g.tube) (hwhole : W.push ρ = Q.whole)
    {v : B → G} (hv : (W.bundle.pull g.right).SmoothBundleMap R.bundle ⊤ v) (hv_proj : ρ ∘ v = Q.identifyRight)
    (hv_fr : ∀ z ∈ g.rightTube.domain, v (g.rightTube z) * W.frame z = R.frame z) :
    ∃ P : BundleGluing A B X Y G, P.Compatible g ∧ P.push ρ = Q ∧
      P.right = R ∧ P.whole = W ∧ P.identifyRight = v := by
  classical
  -- Fit the pulled-back bundle to Q.left.
  let u := σ ∘ Q.identifyLeft
  have hu_proj : ρ ∘ u = Q.identifyLeft := funext fun _ => hs.proj _
  let T := W.pull g.left
  have hT : T.Compatible g.leftTube := hW.pull hg.smooth_left (fun _ hz => (g.leftTube_dom.mp hz).1) g.left_eq
  have hd : (T.bundle.push ρ).SmoothBundleMap Q.left.bundle ⊤ (ρ ∘ u) := by
    have : T.bundle.push ρ = Q.whole.bundle.pull g.left := by rw [← hwhole]; rfl
    rw [this, hu_proj]
    exact hQ.regular_left_map
  let U := T.bundle.refit ρ σ Q.left.bundle u
  have hU : U.Regular ⊤ := hT.regular_bundle.refit hQ.left.regular_bundle hd hs.one (hs.sm _)
  have hu : T.bundle.SmoothBundleMap U ⊤ u := hd.refit hT.regular_bundle hQ.left.regular_bundle (hs.sm _)
  have hU_proj : U.push ρ = Q.left.bundle := T.bundle.push_refit ρ σ _ _ hs.proj
  -- Use transported frame, adjusting values outside the valid tube.
  let f (z : ℝ × Y) := u (g.leftTube z) * W.frame z
  have hf : (U.pull g.leftTube.embedding).SmoothFrameOn ⊤ f g.leftTube.domain :=
    (hu.pull_smoothOn hg.regular_leftTube.smoothOn).act hT.smooth_frame
  have hbg : (U.pull g.leftTube.embedding).push ρ = Q.left.bundle.pull g.leftTube.embedding := by rw [← hU_proj]; rfl
  obtain ⟨f',hf',hf'_proj,hfix⟩ := correct_frame hs hbg hf hQ.left.smooth_frame
  refine ⟨⟨⟨U,f'⟩, R, W, u, v⟩,
    ⟨⟨hU,hf'⟩,hR,hW,hu,hv,?_,hv_fr⟩,
    BundleGluing.ext (FramedBundle.ext hU_proj hf'_proj) hright hwhole hu_proj hv_proj,
    rfl,rfl,rfl⟩
  intro z hz
  change f z = f' z
  symm
  apply hfix
  have hfr : ρ (W.frame z) = Q.whole.frame z := by rw [← hwhole]; rfl
  unfold f
  rw [map_mul, show ρ (u (g.leftTube z)) = Q.identifyLeft (g.leftTube z) from congrFun hu_proj _, hfr, hQ.left_frame z hz]

/-- Given whole bundle (without frame), right framed bundle and
identification, lift a gluing, assuming extension of frames. -/
theorem exists_glue_of_right_unframed (hg : g.Regular) (hs : ExtendedFrame ρ σ)
    (hQ : Q.Compatible g)
    (hR : R.Compatible g.rightTube) (hright : R.push ρ = Q.right)
    {W : Bundle X G} (hW : W.Regular ⊤) (hwhole : W.push ρ = Q.whole.bundle)
    {v : B → G} (hv : (W.pull g.right).SmoothBundleMap R.bundle ⊤ v) (hv_proj : ρ ∘ v = Q.identifyRight)
    (extend : ∀ (T : Bundle (ℝ × Y) G) (f : ℝ × Y → G),
      T.RegularOn ⊤ g.tube.domain → T.SmoothFrameOn ⊤ f g.rightTube.domain →
      ∃ F, T.SmoothFrameOn ⊤ F g.tube.domain ∧ EqOn F f g.rightTube.domain) :
    ∃ P : BundleGluing A B X Y G, P.Compatible g ∧ P.push ρ = Q ∧
      P.right = R ∧ P.whole.bundle = W ∧ P.identifyRight = v := by
  -- Extend the frame pulled back from R via v.
  let f (z : ℝ × Y) := (v (g.rightTube z))⁻¹ * R.frame z
  have hf : (W.pull g.tube.embedding).SmoothFrameOn ⊤ f g.rightTube.domain :=
    (W.agreesOn_pull g.right_eq).smoothFrameOn ((hv.inv.pull_smoothOn hg.regular_rightTube.smoothOn).act hR.smooth_frame)
  obtain ⟨F, hF, he⟩ := extend _ _ (hW.pull_smoothOn hg.tube.smoothOn) hf
  -- Ensure prescribed projection.
  have hp : (W.pull g.tube.embedding).push ρ = Q.whole.bundle.pull g.tube.embedding := by rw [← hwhole]; rfl
  obtain ⟨F', hF', hproj, hfix⟩ := correct_frame hs hp hF hQ.whole.smooth_frame
  have hfr (z) (hz : z ∈ g.rightTube.domain) : v (g.rightTube z) * F' z = R.frame z := by
    have hr : ρ (R.frame z) = Q.right.frame z := by rw [← hright]; rfl
    have hv' : ρ (v (g.rightTube z)) = Q.identifyRight (g.rightTube z) := congrFun hv_proj _
    have heq : ρ (F z) = Q.whole.frame z := by
      rw [he hz]
      unfold f
      rw [map_mul, map_inv, hr, hv', ← hQ.right_frame z hz, inv_mul_cancel_left]
    rw [hfix _ heq, he hz]
    exact mul_inv_cancel_left ..
  obtain ⟨P,hP,hpush,hR,hW,hv⟩ :=
    exists_glue_over_of_right hg hs hQ hR hright (W := ⟨W,F'⟩) ⟨hW,hF'⟩
      (FramedBundle.ext hwhole hproj) hv hv_proj hfr
  exact ⟨P,hP,hpush,hR,congrArg FramedBundle.bundle hW,hv⟩

omit [SmoothGroup H] in
/-- Rebase a gluing over the background to an isomorphic whole bundle. -/
theorem rebase_over (hg : g.Regular) {P : BundleGluing A B X Y G}
    (hP : P.Compatible g) (hp : P.push ρ = Q)
    {W : Bundle X G} (hW : W.Regular ⊤) (hwhole : W.push ρ = Q.whole.bundle)
    {w : X → G} (hw : P.whole.bundle.SmoothBundleMap W ⊤ w) (hw' : ∀ x, ρ (w x) = 1) :
    ∃ P' : BundleGluing A B X Y G, P'.Compatible g ∧ P'.push ρ = Q ∧ P'.left = P.left ∧
      P'.right = P.right ∧ P'.whole.bundle = W ∧
      P'.identifyRight = fun b => P.identifyRight b * (w (g.right b))⁻¹ := by
  subst Q
  refine ⟨_, rebase_ok hg hP hW hw, ?_, rfl, rfl, rfl, rfl⟩
  refine BundleGluing.ext rfl rfl (FramedBundle.ext hwhole ?_) ?_ ?_ <;>
    funext <;> simp [hw']

end Yamabe.Clutching.MarkedFillings.SeamGluing

end

end

end OAI
