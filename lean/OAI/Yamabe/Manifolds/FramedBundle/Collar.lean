module

public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
public import OAI.Yamabe.Manifolds.Tube.Gluing

namespace OAI

/-!
# Framed bundles

A principal bundle presented with an additional trivialization/framing
on a specified tube (e.g. collar). We also define compatibility data for
a tube gluing diagram: a bundle on the glued space and one on each half,
with identifications covering the inclusions respecting tube framings all
the way up the tube (not just at the seam).

All the bundles and identifications are raw: regularity/compatibility
conditions `FramedBundle.Compatible`, `BundleGluing.Compatible` separately.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Manifolds

/-- Raw bundle on X equipped with frame on tube with section Y. -/
@[ext] structure FramedBundle (X Y G : Type*) where
  bundle : Bundle X G
  frame : ℝ × Y → G

namespace FramedBundle

variable {X Y G H Z : Type*}

/-- Trivial framed bundle. -/
instance [One G] : One (FramedBundle X Y G) := ⟨⟨1, 1⟩⟩

/-- Strict pullback along a map into X compatible with tubes. -/
def pull (P : FramedBundle X Y G) (f : Z → X) : FramedBundle Z Y G :=
  ⟨P.bundle.pull f, P.frame⟩

/-- Change structure group. -/
def push (P : FramedBundle X Y G) (ρ : G → H) : FramedBundle X Y H :=
  ⟨P.bundle.push ρ, ρ ∘ P.frame⟩

/-- Product bundle. -/
def prod (P : FramedBundle X Y G) (Q : FramedBundle X Y H) : FramedBundle X Y (G × H) :=
  ⟨P.bundle.prod Q.bundle, fun z => (P.frame z, Q.frame z)⟩

@[simp] theorem bundle_one [One G] : (1 : FramedBundle X Y G).bundle = 1 := rfl
@[simp] theorem frame_one [One G] : (1 : FramedBundle X Y G).frame = 1 := rfl

@[simp] theorem bundle_pull (P : FramedBundle X Y G) (f : Z → X) :
    (P.pull f).bundle = P.bundle.pull f := rfl
@[simp] theorem frame_pull (P : FramedBundle X Y G) (f : Z → X) :
    (P.pull f).frame = P.frame := rfl

@[simp] theorem bundle_push (P : FramedBundle X Y G) (ρ : G → H) :
    (P.push ρ).bundle = P.bundle.push ρ := rfl
@[simp] theorem frame_push (P : FramedBundle X Y G) (ρ : G → H) (z : ℝ × Y) :
    (P.push ρ).frame z = ρ (P.frame z) := rfl

@[simp] theorem bundle_prod (P : FramedBundle X Y G) (Q : FramedBundle X Y H) :
    (P.prod Q).bundle = P.bundle.prod Q.bundle := rfl
@[simp] theorem frame_prod (P : FramedBundle X Y G) (Q : FramedBundle X Y H) (z : ℝ × Y) :
    (P.prod Q).frame z = (P.frame z, Q.frame z) := rfl

/-- Regularity. -/
structure Compatible [Group G] [TopologicalSpace G] [Space G]
    [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
    (P : FramedBundle X Y G) (t : Tube X Y) : Prop where
  regular_bundle : P.bundle.Regular ⊤
  smooth_frame : (P.bundle.pull t.embedding).SmoothFrameOn ⊤ P.frame t.domain

end FramedBundle

/-- Raw gluing diagram of bundles. `u` maps the whole bundle to the left
bundle at corresponding points over A; similarly `v` for B. -/
@[ext] structure BundleGluing (A B X Y G : Type*) where
  left : FramedBundle A Y G
  right : FramedBundle B Y G
  whole : FramedBundle X Y G
  identifyLeft : A → G
  identifyRight : B → G

namespace BundleGluing

variable {A B X Y G H : Type*}

/-- Trivial glued bundle. -/
instance [One G] : One (BundleGluing A B X Y G) := ⟨⟨1, 1, 1, 1, 1⟩⟩

/-- Restrict a single framed bundle to a gluing diagram. -/
def restrict [One G] (g : Glue A B X Y) (P : FramedBundle X Y G) : BundleGluing A B X Y G :=
  ⟨P.pull g.left, P.pull g.right, P, 1, 1⟩

/-- Change structure group. -/
def push (P : BundleGluing A B X Y G) (ρ : G → H) : BundleGluing A B X Y H :=
  ⟨P.left.push ρ, P.right.push ρ, P.whole.push ρ, ρ ∘ P.identifyLeft, ρ ∘ P.identifyRight⟩

/-- Product bundle. -/
def prod (P : BundleGluing A B X Y G) (Q : BundleGluing A B X Y H) :
    BundleGluing A B X Y (G × H) :=
  ⟨P.left.prod Q.left, P.right.prod Q.right, P.whole.prod Q.whole,
    fun a => (P.identifyLeft a, Q.identifyLeft a), fun b => (P.identifyRight b, Q.identifyRight b)⟩

@[simp] theorem left_one [One G] :
    (1 : BundleGluing A B X Y G).left = 1 := rfl
@[simp] theorem right_one [One G] :
    (1 : BundleGluing A B X Y G).right = 1 := rfl
@[simp] theorem whole_one [One G] :
    (1 : BundleGluing A B X Y G).whole = 1 := rfl
@[simp] theorem u_one [One G] :
    (1 : BundleGluing A B X Y G).identifyLeft = 1 := rfl
@[simp] theorem v_one [One G] :
    (1 : BundleGluing A B X Y G).identifyRight = 1 := rfl

@[simp] theorem left_restrict [One G] (g : Glue A B X Y) (P : FramedBundle X Y G) :
    (restrict g P).left = P.pull g.left := rfl
@[simp] theorem right_restrict [One G] (g : Glue A B X Y) (P : FramedBundle X Y G) :
    (restrict g P).right = P.pull g.right := rfl
@[simp] theorem whole_restrict [One G] (g : Glue A B X Y) (P : FramedBundle X Y G) :
    (restrict g P).whole = P := rfl
@[simp] theorem u_restrict [One G] (g : Glue A B X Y) (P : FramedBundle X Y G) :
    (restrict g P).identifyLeft = 1 := rfl
@[simp] theorem v_restrict [One G] (g : Glue A B X Y) (P : FramedBundle X Y G) :
    (restrict g P).identifyRight = 1 := rfl

@[simp] theorem left_push (P : BundleGluing A B X Y G) (ρ : G → H) :
    (P.push ρ).left = P.left.push ρ := rfl
@[simp] theorem right_push (P : BundleGluing A B X Y G) (ρ : G → H) :
    (P.push ρ).right = P.right.push ρ := rfl
@[simp] theorem whole_push (P : BundleGluing A B X Y G) (ρ : G → H) :
    (P.push ρ).whole = P.whole.push ρ := rfl
@[simp] theorem u_push (P : BundleGluing A B X Y G) (ρ : G → H) :
    (P.push ρ).identifyLeft = ρ ∘ P.identifyLeft := rfl
@[simp] theorem v_push (P : BundleGluing A B X Y G) (ρ : G → H) :
    (P.push ρ).identifyRight = ρ ∘ P.identifyRight := rfl

@[simp] theorem left_prod (P : BundleGluing A B X Y G) (Q : BundleGluing A B X Y H) :
    (P.prod Q).left = P.left.prod Q.left := rfl
@[simp] theorem right_prod (P : BundleGluing A B X Y G) (Q : BundleGluing A B X Y H) :
    (P.prod Q).right = P.right.prod Q.right := rfl
@[simp] theorem whole_prod (P : BundleGluing A B X Y G) (Q : BundleGluing A B X Y H) :
    (P.prod Q).whole = P.whole.prod Q.whole := rfl
@[simp] theorem u_prod (P : BundleGluing A B X Y G) (Q : BundleGluing A B X Y H) :
    (P.prod Q).identifyLeft = (fun x => (P.identifyLeft x, Q.identifyLeft x)) := rfl
@[simp] theorem v_prod (P : BundleGluing A B X Y G) (Q : BundleGluing A B X Y H) :
    (P.prod Q).identifyRight = (fun x => (P.identifyRight x, Q.identifyRight x)) := rfl

/-- Compatibility. -/
structure Compatible [Group G] [TopologicalSpace G] [Space G]
    [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
    [TopologicalSpace A] [Space A] [TopologicalSpace B] [Space B]
    (P : BundleGluing A B X Y G) (g : Glue A B X Y) : Prop where
  left : P.left.Compatible g.leftTube
  right : P.right.Compatible g.rightTube
  whole : P.whole.Compatible g.tube
  regular_left_map : (P.whole.bundle.pull g.left).SmoothBundleMap P.left.bundle ⊤ P.identifyLeft
  regular_right_map : (P.whole.bundle.pull g.right).SmoothBundleMap P.right.bundle ⊤ P.identifyRight
  left_frame : ∀ z ∈ g.leftTube.domain, P.identifyLeft (g.leftTube.embedding z) * P.whole.frame z = P.left.frame z
  right_frame : ∀ z ∈ g.rightTube.domain, P.identifyRight (g.rightTube.embedding z) * P.whole.frame z = P.right.frame z

end BundleGluing

end Yamabe.Manifolds

end

end

end OAI
