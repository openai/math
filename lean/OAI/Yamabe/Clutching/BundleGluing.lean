module
public import OAI.Yamabe.Manifolds.FramedBundle.Basic

namespace OAI

/-!
# Constructing bundles by gluing

Given framed bundles on the two sides of a smooth gluing, we build a bundle
on the whole space together with compatible frames and isomorphisms on
restriction to either side. This file treats general structure group;
a subsequent file addresses the prescribed projection of structure group.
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

variable {g : Glue A B X Y}

private theorem range_nhds {t : Tube X Y} (ht : t.Regular) {x : X} (hx : x ∈ t.range) :
    t.range ∈ 𝓝 x := by
  simpa only [nhdsWithin_univ] using ht.nhds hx

private theorem cover (hg : g.Regular) (x : X) :
    g.tube.range ∈ 𝓝 x ∨ range g.left ∈ 𝓝 x ∨ range g.right ∈ 𝓝 x := by
  by_cases hl : x ∈ range g.left
  · by_cases hr : x ∈ range g.right
    · exact Or.inl (range_nhds hg.tube (g.tube.seam_subset
        (g.inter ▸ (show x ∈ range g.left ∩ range g.right from ⟨hl,hr⟩))))
    · exact Or.inr (Or.inl (mem_of_superset (hg.closed_right.isOpen_compl.mem_nhds hr)
        (fun y hy => (g.cases y).resolve_right hy)))
  · exact Or.inr (Or.inr (mem_of_superset (hg.closed_left.isOpen_compl.mem_nhds hl)
      (fun y hy => (g.cases y).resolve_left hy)))

/-! ## Local criteria -/

omit [SmoothGroup G] in
/-- Descending an isomorphism regularity claim. -/
theorem ho_descend {n : ℕ∞} {s : Set Y} {t : Set X} {i : Y → X} {r : X → Y}
    {P Q : Bundle X G} {f : X → G}
    (h : (P.pull i).SmoothBundleMapOn (Q.pull i) n (f ∘ i) s)
    (hr : SmoothOn n r t) (hm : MapsTo r t s) (hi : LeftInvOn i r t) :
    P.SmoothBundleMapOn Q n f t := by
  intro x hx
  refine (h.pull hr hm x hx).smoothWithin.congr_of_mem ?_ hx
  intro y hy
  simp only [Bundle.frame_pull, Function.comp_apply, hi hx, hi hy]

private theorem good_descend {n : ℕ∞} {s : Set Y} {t : Set X} {i : Y → X} {r : X → Y}
    {P : Bundle X G}
    (h : (P.pull i).RegularOn n s)
    (hr : SmoothOn n r t) (hm : MapsTo r t s) (hi : LeftInvOn i r t) :
    P.RegularOn n t := by
  refine (h.pull hr hm).transport (f := fun _ => 1) ?_ ?_
  · intro x hx
    refine (smoothWithin_const (y := (1 : G))).congr_of_mem ?_ hx
    intro y hy
    simp [hi hx, hi hy]
  · intro x hx
    simpa [hi hx] using (h.pull hr hm).self hx

private theorem good_of_cover (hg : g.Regular) {P : Bundle X G}
    (hl : (P.pull g.left).Regular ⊤) (hr : (P.pull g.right).Regular ⊤)
    (ht : (P.pull g.tube.embedding).RegularOn ⊤ g.tube.domain) :
    P.Regular ⊤ := by
  intro x
  rcases cover hg x with hx|hx|hx
  · exact (good_descend ht hg.tube.smoothOn_inv g.tube.mapsTo_inv (fun _ h => g.tube.embedding_inv h)).regularAt hx
  · exact (good_descend (s := univ) hl.regularOn hg.smoothOn_left (mapsTo_univ ..)
      (fun _ h => g.left_leftInv h)).regularAt hx
  · exact (good_descend (s := univ) hr.regularOn hg.smoothOn_right (mapsTo_univ ..)
      (fun _ h => g.right_rightInv h)).regularAt hx

omit [SmoothGroup G] in
private theorem smoothBundleMap_of_cover (hg : g.Regular) {P Q : Bundle X G} {f : X → G}
    (hl : (P.pull g.left).SmoothBundleMap (Q.pull g.left) ⊤ (f ∘ g.left))
    (hr : (P.pull g.right).SmoothBundleMap (Q.pull g.right) ⊤ (f ∘ g.right))
    (ht : (P.pull g.tube.embedding).SmoothBundleMapOn (Q.pull g.tube.embedding) ⊤ (f ∘ g.tube.embedding) g.tube.domain) :
    P.SmoothBundleMap Q ⊤ f := by
  intro x
  rcases cover hg x with hx|hx|hx
  · exact (ho_descend ht hg.tube.smoothOn_inv g.tube.mapsTo_inv (fun _ h => g.tube.embedding_inv h)).smoothBundleMapAt hx
  · exact (ho_descend (s := univ) hl.smoothBundleMapOn hg.smoothOn_left (mapsTo_univ ..)
      (fun _ h => g.left_leftInv h)).smoothBundleMapAt hx
  · exact (ho_descend (s := univ) hr.smoothBundleMapOn hg.smoothOn_right (mapsTo_univ ..)
      (fun _ h => g.right_rightInv h)).smoothBundleMapAt hx

variable {L : FramedBundle A Y G} {R : FramedBundle B Y G} {F : ℝ × Y → G} {u : A → G} {v : B → G}

/-- Compatible gluings with the same halves, tube frame, and identifications,
may have chosen different local frames on the whole, but the identity
between the resulting bundles is a smooth isomorphism. -/
theorem whole_unique {P P' : Bundle X G} (hg : g.Regular)
    (hp : (BundleGluing.mk L R ⟨P,F⟩ u v).Compatible g)
    (hp' : (BundleGluing.mk L R ⟨P',F⟩ u v).Compatible g) :
    P.SmoothBundleMap P' ⊤ (fun _ => 1) := by
  apply smoothBundleMap_of_cover hg
  · simpa [Function.comp_def] using hp'.regular_left_map.inv.mul hp.regular_left_map
  · simpa [Function.comp_def] using hp'.regular_right_map.inv.mul hp.regular_right_map
  · simpa [Function.comp_def] using hp'.whole.smooth_frame.mul_inv hp.whole.smooth_frame

/-! ## Free choice of local bundle frames -/

private theorem ok_of_criteria (hg : g.Regular)
    (hL : L.Compatible g.leftTube) (hR : R.Compatible g.rightTube)
    (hu : ∀ z ∈ g.leftTube.domain, u (g.leftTube z) * F z = L.frame z)
    (hv : ∀ z ∈ g.rightTube.domain, v (g.rightTube z) * F z = R.frame z)
    {P : Bundle X G} (hn : ∀ x, P.frame x x = 1)
    (hF : (P.pull g.tube.embedding).SmoothFrameOn ⊤ F g.tube.domain)
    (hsu : (P.pull g.left).SmoothBundleMap L.bundle ⊤ u)
    (hsv : (P.pull g.right).SmoothBundleMap R.bundle ⊤ v) :
    (BundleGluing.mk L R ⟨P,F⟩ u v).Compatible g := by
  refine ⟨hL,hR,⟨good_of_cover hg ?_ ?_ ?_, hF⟩, hsu, hsv, hu, hv⟩
  · exact hL.regular_bundle.transport hsu.inv (fun x => hn _)
  · exact hR.regular_bundle.transport hsv.inv (fun x => hn _)
  · exact Bundle.RegularOn.of_smoothFrameOn hF (fun z _ => hn _)

/-- The isomorphism on a side is automatically smooth on its tube,
by compatibility of framings; outside the tube it suffices that local
frames were transported explicitly. -/
private theorem smoothBundleMap_of_transport {t : Tube A Y} {P : Bundle A G}
    (ht : t.Regular) (hL : L.Compatible t)
    (hu : ∀ z ∈ t.domain, u (t z) * F z = L.frame z)
    (hF : (P.pull t.embedding).SmoothFrameOn ⊤ F t.domain)
    (hout : ∀ a ∉ t.range, ∀ b,
      P.frame a b = (u b)⁻¹ * L.bundle.frame a b * u a) :
    P.SmoothBundleMap L.bundle ⊤ u := by
  have h : (P.pull t.embedding).SmoothBundleMapOn (L.bundle.pull t.embedding) ⊤ (u ∘ t.embedding) t.domain := by
    apply (hL.smooth_frame.mul_inv hF).congr
    intro z hz
    rw [← hu z hz, mul_inv_cancel_right]
    rfl
  intro a
  by_cases ha : a ∈ t.range
  · exact (ho_descend h ht.smoothOn_inv t.mapsTo_inv (fun _ h => t.embedding_inv h)).smoothBundleMapAt (range_nhds ht ha)
  · have he (b : A) :
        (L.bundle.frame a b)⁻¹ * u b * P.frame a b = u a := by
      rw [hout a ha]
      simp [mul_assoc]
    simp only [Bundle.SmoothBundleMapAt, Bundle.SmoothBundleMapWithin, he]
    exact smoothWithin_const

omit [TopologicalSpace A] [Space A] [SmoothGroup G] in
private theorem fo_tube {t : Tube A Y} {P : Bundle A G}
    (h : ∀ z ∈ t.domain, ∀ w ∈ t.domain,
      P.frame (t z) (t w) = F w * (F z)⁻¹) :
    (P.pull t.embedding).SmoothFrameOn ⊤ F t.domain := by
  intro z hz
  refine (smoothWithin_const (y := F z)).congr_of_mem ?_ hz
  intro w hw
  rw [Bundle.frame_pull, h z hz w hw]
  simp

omit [TopologicalSpace X] [Space X] [SmoothGroup G] in
/-- Choose a local frame at a single center, respecting the
transport requirements for that center. On the tube we use the
given tube frame itself (normalized at the center); outside we use
the frame from the relevant half (transported by u or v). -/
private theorem choose_local_frame (g : Glue A B X Y)
    (hL : L.Compatible g.leftTube) (hR : R.Compatible g.rightTube)
    (F : ℝ × Y → G) (u : A → G) (v : B → G) (x : X) :
    ∃ f : X → G, f x = 1 ∧
      (∀ z ∈ g.tube.domain, g.tube z = x →
        ∀ w ∈ g.tube.domain, f (g.tube w) = F w * (F z)⁻¹) ∧
      (∀ a ∉ g.leftTube.range, g.left a = x →
        ∀ a', f (g.left a') = (u a')⁻¹ * L.bundle.frame a a' * u a) ∧
      (∀ b ∉ g.rightTube.range, g.right b = x →
        ∀ b', f (g.right b') = (v b')⁻¹ * R.bundle.frame b b' * v b) := by
  by_cases hx : x ∈ g.tube.range
  · refine ⟨fun y => F (g.tube.inv y) * (F (g.tube.inv x))⁻¹,
      mul_inv_cancel _, ?_, ?_, ?_⟩
    · intro z hz he w hw
      dsimp only
      rw [g.tube.inv_embedding hw, ← he, g.tube.inv_embedding hz]
    · rintro a ha rfl
      exact (ha (g.left_mem_tube.mp hx)).elim
    · rintro b hb rfl
      exact (hb (g.right_mem_tube.mp hx)).elim
  rcases g.cases x with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · refine ⟨fun y => (u (g.leftInv y))⁻¹ * L.bundle.frame a (g.leftInv y) * u a,
      by simp [g.left_inv a, hL.regular_bundle.self], ?_, ?_, ?_⟩
    · exact fun z hz he => (hx ⟨_,hz,he⟩).elim
    · intro b _ he a'
      dsimp only
      rw [g.left_inv, g.left_inj he]
    · intro b hb he
      exact (hb (g.rightTube.seam_subset (g.right_mem_left.mp ⟨_,he.symm⟩))).elim
  · refine ⟨fun y => (v (g.rightInv y))⁻¹ * R.bundle.frame b (g.rightInv y) * v b,
      by simp [g.right_inv b, hR.regular_bundle.self], ?_, ?_, ?_⟩
    · exact fun z hz he => (hx ⟨_,hz,he⟩).elim
    · intro a ha he
      exact (ha (g.leftTube.seam_subset (g.left_mem_right.mp ⟨_,he.symm⟩))).elim
    · intro a _ he b'
      dsimp only
      rw [g.right_inv, g.right_inj he]

/-- Bundle gluing with given tube frame and given compatible raw
identifications at every point. -/
theorem exists_whole (hg : g.Regular)
    (hL : L.Compatible g.leftTube) (hR : R.Compatible g.rightTube)
    (hu : ∀ z ∈ g.leftTube.domain, u (g.leftTube z) * F z = L.frame z)
    (hv : ∀ z ∈ g.rightTube.domain, v (g.rightTube z) * F z = R.frame z) :
    ∃ P : Bundle X G, (BundleGluing.mk L R ⟨P,F⟩ u v).Compatible g := by
  choose f hn ht hl hr using choose_local_frame g hL hR F u v
  refine ⟨⟨f⟩, ok_of_criteria hg hL hR hu hv hn ?_ ?_ ?_⟩
  · exact fo_tube (fun z hz => ht _ z hz rfl)
  · refine smoothBundleMap_of_transport hg.regular_leftTube hL hu (fo_tube ?_) (fun a ha => hl _ a ha rfl)
    intro z hz w hw
    rw [Bundle.frame_pull, g.left_emb hz, g.left_emb hw]
    exact ht _ z (g.leftTube_dom.mp hz).1 rfl w (g.leftTube_dom.mp hw).1
  · refine smoothBundleMap_of_transport hg.regular_rightTube hR hv (fo_tube ?_) (fun b hb => hr _ b hb rfl)
    intro z hz w hw
    rw [Bundle.frame_pull, g.right_emb hz, g.right_emb hw]
    exact ht _ z (g.rightTube_dom.mp hz).1 rfl w (g.rightTube_dom.mp hw).1

/-- Replace the whole bundle by a smoothly isomorphic bundle. -/
theorem rebase_ok (hg : g.Regular) {P : BundleGluing A B X Y G}
    (hP : P.Compatible g) {W : Bundle X G} (hW : W.Regular ⊤) {w : X → G}
    (hw : P.whole.bundle.SmoothBundleMap W ⊤ w) :
    (BundleGluing.mk P.left P.right
      ⟨W, fun z => w (g.tube z) * P.whole.frame z⟩
      (fun a => P.identifyLeft a * (w (g.left a))⁻¹)
      (fun b => P.identifyRight b * (w (g.right b))⁻¹)).Compatible g := by
  refine ⟨hP.left, hP.right, ⟨hW, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (hw.pull_smoothOn hg.tube.smoothOn).act hP.whole.smooth_frame
  · exact hP.regular_left_map.mul (hw.pull hg.smooth_left).inv
  · exact hP.regular_right_map.mul (hw.pull hg.smooth_right).inv
  · intro z hz
    simpa [g.left_emb hz, mul_assoc] using hP.left_frame z hz
  · intro z hz
    simpa [g.right_emb hz, mul_assoc] using hP.right_frame z hz

theorem rebase_one_ok (hg : g.Regular) {P : BundleGluing A B X Y G}
    (hP : P.Compatible g) {W : Bundle X G} (hW : W.Regular ⊤)
    (hw : P.whole.bundle.SmoothBundleMap W ⊤ (fun _ => 1)) :
    (BundleGluing.mk P.left P.right ⟨W, P.whole.frame⟩ P.identifyLeft P.identifyRight).Compatible g := by
  simpa using rebase_ok hg hP hW hw

end Yamabe.Clutching.MarkedFillings.SeamGluing

end

end

end OAI
