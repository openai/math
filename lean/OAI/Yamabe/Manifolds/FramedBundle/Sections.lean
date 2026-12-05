module

public import OAI.Yamabe.Manifolds.FramedBundle.Collar

namespace OAI

/-!
# Framed vector bundles
-/

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

/-- Raw framed vector bundle. -/
abbrev FramedVectorBundle (X Y E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  FramedBundle X Y (E ≃L[ℝ] E)

/-- Raw vector bundle gluing. -/
abbrev VectorBundleGluing (A B X Y E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  BundleGluing A B X Y (E ≃L[ℝ] E)

variable {A B X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FramedBundle

/-- Section in the tube frame. -/
def inTubeFrame (P : FramedVectorBundle X Y E) (t : Tube X Y) (s : X → E) : ℝ × Y → E :=
  fun z => (P.frame z).symm (s (t.embedding z))

/-- Linear version of `rep`. -/
def inTubeFrameL (P : FramedVectorBundle X Y E) (t : Tube X Y) :
    (X → E) →ₗ[ℝ] (ℝ × Y → E) where
  toFun := P.inTubeFrame t
  map_add' := by intros; funext; simp [inTubeFrame]
  map_smul' := by intros; funext; simp [inTubeFrame]

@[simp] theorem inTubeFrameL_apply (P : FramedVectorBundle X Y E) (t : Tube X Y) (s : X → E) :
    P.inTubeFrameL t s = P.inTubeFrame t s := rfl

end FramedBundle

namespace BundleGluing

/-- Restrict a section to the left half using the bundle identification. -/
def leftSection (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y) (s : X → E) : A → E :=
  fun x => P.identifyLeft x (s (g.left x))

def leftSectionL (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y) :
    (X → E) →ₗ[ℝ] (A → E) where
  toFun := P.leftSection g
  map_add' := by intros; funext; simp [leftSection]
  map_smul' := by intros; funext; simp [leftSection]

@[simp] theorem leftSectionL_apply (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y) (s : X → E) :
    P.leftSectionL g s = P.leftSection g s := rfl

/-- Restrict a section to the right half using the bundle identification. -/
def rightSection (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y) (s : X → E) : B → E :=
  fun x => P.identifyRight x (s (g.right x))

def rightSectionL (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y) :
    (X → E) →ₗ[ℝ] (B → E) where
  toFun := P.rightSection g
  map_add' := by intros; funext; simp [rightSection]
  map_smul' := by intros; funext; simp [rightSection]

@[simp] theorem rightSectionL_apply (P : VectorBundleGluing A B X Y E) (g : Glue A B X Y) (s : X → E) :
    P.rightSectionL g s = P.rightSection g s := rfl

end BundleGluing

end Yamabe.Manifolds

end

end

end OAI
