module

public import OAI.Yamabe.Manifolds.FramedBundle.Sections
public import OAI.Yamabe.Manifolds.Tube.Domains

namespace OAI

/-!
# Cutting and gluing vector sections as sets
-/

@[expose] public section
noncomputable section
open Set

namespace Yamabe.Manifolds

variable {A B X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FramedBundle

variable (P : FramedVectorBundle X Y E) (t : Tube X Y)

theorem frame_inTubeFrame (s : X → E) (z : ℝ × Y) :
    P.frame z (P.inTubeFrame t s z) = s (t z) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

theorem inTubeFrame_eq_iff {s s' : X → E} {z : ℝ × Y} :
    P.inTubeFrame t s z = P.inTubeFrame t s' z ↔ s (t z) = s' (t z) :=
  (P.frame z).symm.injective.eq_iff

@[simp] theorem inTubeFrame_zero : P.inTubeFrame t 0 = 0 :=
  map_zero (P.inTubeFrameL t)

@[simp] theorem inTubeFrame_add (s s' : X → E) :
    P.inTubeFrame t (s + s') = P.inTubeFrame t s + P.inTubeFrame t s' :=
  map_add (P.inTubeFrameL t) s s'

@[simp] theorem inTubeFrame_sub (s s' : X → E) :
    P.inTubeFrame t (s - s') = P.inTubeFrame t s - P.inTubeFrame t s' :=
  map_sub (P.inTubeFrameL t) s s'

@[simp] theorem inTubeFrame_neg (s : X → E) :
    P.inTubeFrame t (-s) = -P.inTubeFrame t s :=
  map_neg (P.inTubeFrameL t) s

@[simp] theorem inTubeFrame_smul (c : ℝ) (s : X → E) :
    P.inTubeFrame t (c • s) = c • P.inTubeFrame t s :=
  map_smul (P.inTubeFrameL t) c s

end FramedBundle

namespace BundleGluing

variable (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y)

/-- Total raw gluing, given any two sections. At the seam values are taken from the left. -/
def joinSections (l : A → E) (r : B → E) : X → E :=
  g.join (fun a => (P.identifyLeft a).symm (l a)) (fun b => (P.identifyRight b).symm (r b))

@[simp] theorem leftSection_zero : P.leftSection g 0 = 0 :=
  map_zero (P.leftSectionL g)

@[simp] theorem leftSection_add (s s' : X → E) :
    P.leftSection g (s + s') = P.leftSection g s + P.leftSection g s' :=
  map_add (P.leftSectionL g) s s'

@[simp] theorem leftSection_sub (s s' : X → E) :
    P.leftSection g (s - s') = P.leftSection g s - P.leftSection g s' :=
  map_sub (P.leftSectionL g) s s'

@[simp] theorem leftSection_neg (s : X → E) :
    P.leftSection g (-s) = -P.leftSection g s :=
  map_neg (P.leftSectionL g) s

@[simp] theorem leftSection_smul (c : ℝ) (s : X → E) :
    P.leftSection g (c • s) = c • P.leftSection g s :=
  map_smul (P.leftSectionL g) c s

@[simp] theorem rightSection_zero : P.rightSection g 0 = 0 :=
  map_zero (P.rightSectionL g)

@[simp] theorem rightSection_add (s s' : X → E) :
    P.rightSection g (s + s') = P.rightSection g s + P.rightSection g s' :=
  map_add (P.rightSectionL g) s s'

@[simp] theorem rightSection_sub (s s' : X → E) :
    P.rightSection g (s - s') = P.rightSection g s - P.rightSection g s' :=
  map_sub (P.rightSectionL g) s s'

@[simp] theorem rightSection_neg (s : X → E) :
    P.rightSection g (-s) = -P.rightSection g s :=
  map_neg (P.rightSectionL g) s

@[simp] theorem rightSection_smul (c : ℝ) (s : X → E) :
    P.rightSection g (c • s) = c • P.rightSection g s :=
  map_smul (P.rightSectionL g) c s

theorem leftSection_eq_iff {s s' : X → E} {a : A} :
    P.leftSection g s a = P.leftSection g s' a ↔ s (g.left a) = s' (g.left a) :=
  (P.identifyLeft a).injective.eq_iff

theorem rightSection_eq_iff {s s' : X → E} {b : B} :
    P.rightSection g s b = P.rightSection g s' b ↔ s (g.right b) = s' (g.right b) :=
  (P.identifyRight b).injective.eq_iff

theorem ext_sect {s s' : X → E}
    (hl : P.leftSection g s = P.leftSection g s')
    (hr : P.rightSection g s = P.rightSection g s') :
    s = s' :=
  g.ext_fn (fun a => (P.leftSection_eq_iff g).mp (congrFun hl a))
    (fun b => (P.rightSection_eq_iff g).mp (congrFun hr b))

theorem eq_sect_iff {s s' : X → E} :
    s = s' ↔ P.leftSection g s = P.leftSection g s' ∧ P.rightSection g s = P.rightSection g s' :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩, fun h => P.ext_sect g h.1 h.2⟩

@[simp] theorem left_joinSections (l : A → E) (r : B → E) :
    P.leftSection g (P.joinSections g l r) = l := by
  funext a
  simp [leftSection, joinSections, g.join_left]

theorem right_joinSections_of_raw {l : A → E} {r : B → E}
    (h : ∀ y, (P.identifyLeft (g.leftTube.centralSlice y)).symm (l (g.leftTube.centralSlice y)) =
      (P.identifyRight (g.rightTube.centralSlice y)).symm (r (g.rightTube.centralSlice y))) :
    P.rightSection g (P.joinSections g l r) = r := by
  funext b
  rw [rightSection, joinSections, g.join_right]
  · simp
  · exact h

@[simp] theorem joinSections_restrict (s : X → E) :
    P.joinSections g (P.leftSection g s) (P.rightSection g s) = s :=
  P.ext_sect g (P.left_joinSections ..) (P.right_joinSections_of_raw g (by simp [leftSection,rightSection,
    g.left_mid,g.right_mid]))

variable {P g}
variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
  [TopologicalSpace (E ≃L[ℝ] E)] [Space (E ≃L[ℝ] E)]

namespace Compatible

theorem left_coord (hP : P.Compatible g) (l : A → E) {z : ℝ × Y} (hz : z ∈ g.leftTube.domain) :
    P.whole.frame z (P.left.inTubeFrame g.leftTube l z) = (P.identifyLeft (g.leftTube z)).symm (l (g.leftTube z)) := by
  apply (P.identifyLeft (g.leftTube z)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (P.identifyLeft (g.leftTube z) * P.whole.frame z) (P.left.inTubeFrame g.leftTube l z) = _
  rw [hP.left_frame z hz]
  exact P.left.frame_inTubeFrame _ _ _

theorem right_coord (hP : P.Compatible g) (r : B → E) {z : ℝ × Y} (hz : z ∈ g.rightTube.domain) :
    P.whole.frame z (P.right.inTubeFrame g.rightTube r z) = (P.identifyRight (g.rightTube z)).symm (r (g.rightTube z)) := by
  apply (P.identifyRight (g.rightTube z)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (P.identifyRight (g.rightTube z) * P.whole.frame z) (P.right.inTubeFrame g.rightTube r z) = _
  rw [hP.right_frame z hz]
  exact P.right.frame_inTubeFrame _ _ _

theorem rep_leftSection (hP : P.Compatible g) (s : X → E) :
    EqOn (P.left.inTubeFrame g.leftTube (P.leftSection g s)) (P.whole.inTubeFrame g.tube s) g.leftTube.domain := by
  intro z hz
  apply (P.whole.frame z).injective
  rw [hP.left_coord _ hz, leftSection, ContinuousLinearEquiv.symm_apply_apply, FramedBundle.frame_inTubeFrame, g.left_emb hz]

theorem rep_rightSection (hP : P.Compatible g) (s : X → E) :
    EqOn (P.right.inTubeFrame g.rightTube (P.rightSection g s)) (P.whole.inTubeFrame g.tube s) g.rightTube.domain := by
  intro z hz
  apply (P.whole.frame z).injective
  rw [hP.right_coord _ hz, rightSection, ContinuousLinearEquiv.symm_apply_apply, FramedBundle.frame_inTubeFrame, g.right_emb hz]

theorem match_sect (hP : P.Compatible g) (s : X → E) (y : Y) :
    P.left.inTubeFrame g.leftTube (P.leftSection g s) (0,y) = P.right.inTubeFrame g.rightTube (P.rightSection g s) (0,y) :=
  (hP.rep_leftSection s (g.leftTube.centralSlice_domain y)).trans (hP.rep_rightSection s (g.rightTube.centralSlice_domain y)).symm

theorem right_joinSections (hP : P.Compatible g) {l : A → E} {r : B → E}
    (h : ∀ y, P.left.inTubeFrame g.leftTube l (0,y) = P.right.inTubeFrame g.rightTube r (0,y)) :
    P.rightSection g (P.joinSections g l r) = r := by
  apply P.right_joinSections_of_raw
  intro y
  unfold Tube.centralSlice
  rw [← hP.left_coord _ (g.leftTube.centralSlice_domain y), ← hP.right_coord _ (g.rightTube.centralSlice_domain y), h]

theorem exists_sect (hP : P.Compatible g) {l : A → E} {r : B → E}
    (h : ∀ y, P.left.inTubeFrame g.leftTube l (0,y) = P.right.inTubeFrame g.rightTube r (0,y)) :
    ∃ s : X → E, P.leftSection g s = l ∧ P.rightSection g s = r :=
  ⟨_, P.left_joinSections g _ _, hP.right_joinSections h⟩

end Compatible

end BundleGluing

end Yamabe.Manifolds

end

end

end OAI
