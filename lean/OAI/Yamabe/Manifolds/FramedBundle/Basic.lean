module
public import OAI.Yamabe.Manifolds.FramedBundle.Collar
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Manifolds.Tube.Domains

namespace OAI

/-!
# Basic operations on framed bundles
-/

public section

open Set
namespace Yamabe.Manifolds

variable {A B X Y Z G H : Type*} [Group G] [Group H]

theorem FramedBundle.push_one {F : Type*} [FunLike F G H] [MonoidHomClass F G H] (ρ : F) :
    (1 : FramedBundle X Y G).push ρ = 1 := by
  ext <;> simp

theorem BundleGluing.push_one {F : Type*} [FunLike F G H] [MonoidHomClass F G H] (ρ : F) :
    (1 : BundleGluing A B X Y G).push ρ = 1 := by
  ext <;> simp

variable [TopologicalSpace G] [Space G] [TopologicalSpace H] [Space H]
variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]

namespace FramedBundle

variable {t : Tube X Y}

theorem Compatible.one : (1 : FramedBundle X Y G).Compatible t :=
  ⟨Bundle.regular_one, Bundle.smoothFrameOn_one.mpr smoothOn_const⟩

variable {P : FramedBundle X Y G} {Q : FramedBundle X Y H}

theorem Compatible.push (h : P.Compatible t) (ρ : G →G H) : (P.push ρ).Compatible t :=
  ⟨h.regular_bundle.push ρ, h.smooth_frame.push ρ⟩

theorem Compatible.prod (h : P.Compatible t) (h' : Q.Compatible t) : (P.prod Q).Compatible t :=
  ⟨h.regular_bundle.prod h'.regular_bundle, h.smooth_frame.prod h'.smooth_frame⟩

variable [TopologicalSpace Z] [Space Z]

omit [TopologicalSpace X] [Space X] in
private theorem pull_congr {p : Bundle X G} {s : Set Z} {f f' : Z → X} {a : Z → G}
    (hf : EqOn f f' s) (h : (p.pull f').SmoothFrameOn ⊤ a s) : (p.pull f).SmoothFrameOn ⊤ a s := by
  intro z hz
  refine (h z hz).smoothWithin.congr_of_mem ?_ hz
  intro w hw
  rw [Bundle.frame_pull, Bundle.frame_pull, hf hz, hf hw]

/-- Pullback along a tube-compatible map (includes shrinking). -/
theorem Compatible.pull (h : P.Compatible t) {r : Tube Z Y} {f : Z → X}
    (hf : Smooth ⊤ f) (hs : r.domain ⊆ t.domain)
    (he : EqOn (f ∘ r.embedding) t.embedding r.domain) :
    (P.pull f).Compatible r :=
  ⟨h.regular_bundle.pull hf, pull_congr (p := P.bundle) (f := f ∘ r.embedding) he (h.smooth_frame.mono hs)⟩

/-- Regularity in-place on the tube range. -/
theorem Compatible.frame_range (h : P.Compatible t) (ht : t.Regular) :
    P.bundle.SmoothFrameOn ⊤ (P.frame ∘ t.inv) t.range := by
  have he : EqOn id (t.embedding ∘ t.inv) t.range := fun _ hx => (t.embedding_inv hx).symm
  exact pull_congr he (p := P.bundle) (h.smooth_frame.pull ht.smoothOn_inv t.mapsTo_inv)

/-- Regularity over the seam. -/
theorem Compatible.frame_mid (h : P.Compatible t) :
    (P.bundle.pull t.centralSlice).SmoothFrame ⊤ (fun y => P.frame (0,y)) :=
  Bundle.smoothFrameOn_univ.mp (h.smooth_frame.pull (smoothOn_const.prodMk smoothOn_id) (fun y _ => t.centralSlice_domain y))

end FramedBundle

namespace BundleGluing

variable [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  {g : Glue A B X Y}

theorem Compatible.restrict {P : FramedBundle X Y G} (hg : g.Regular) (h : P.Compatible g.tube) :
    (BundleGluing.restrict g P).Compatible g where
  left := h.pull hg.smooth_left (fun _ hz => (g.leftTube_dom.mp hz).1) g.left_eq
  right := h.pull hg.smooth_right (fun _ hz => (g.rightTube_dom.mp hz).1) g.right_eq
  whole := h
  regular_left_map := Bundle.smoothBundleMap_one
  regular_right_map := Bundle.smoothBundleMap_one
  left_frame := fun _ _ => one_mul _
  right_frame := fun _ _ => one_mul _

theorem Compatible.one : (1 : BundleGluing A B X Y G).Compatible g :=
  ⟨.one, .one, .one, Bundle.smoothBundleMap_one, Bundle.smoothBundleMap_one,
    fun _ _ => one_mul _, fun _ _ => one_mul _⟩

variable {P : BundleGluing A B X Y G} {Q : BundleGluing A B X Y H}

theorem Compatible.push (h : P.Compatible g) (ρ : G →G H) : (P.push ρ).Compatible g where
  left := h.left.push ρ
  right := h.right.push ρ
  whole := h.whole.push ρ
  regular_left_map := h.regular_left_map.push ρ
  regular_right_map := h.regular_right_map.push ρ
  left_frame := fun z hz => (map_mul ρ _ _).symm.trans (congrArg ρ (h.left_frame z hz))
  right_frame := fun z hz => (map_mul ρ _ _).symm.trans (congrArg ρ (h.right_frame z hz))

theorem Compatible.prod (h : P.Compatible g) (h' : Q.Compatible g) : (P.prod Q).Compatible g where
  left := h.left.prod h'.left
  right := h.right.prod h'.right
  whole := h.whole.prod h'.whole
  regular_left_map := h.regular_left_map.prod h'.regular_left_map
  regular_right_map := h.regular_right_map.prod h'.regular_right_map
  left_frame := fun z hz => Prod.ext (h.left_frame z hz) (h'.left_frame z hz)
  right_frame := fun z hz => Prod.ext (h.right_frame z hz) (h'.right_frame z hz)

end BundleGluing

end Yamabe.Manifolds

end

end OAI
