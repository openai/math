module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet

/-!
# Campaign: the static flash test

Static hypotheses for sampling against a voltage-corrected limit.
Scene geometry supplies the flash independently of any prelimit path.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter Topology MulOpposite Sampling
open Wall Scene

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P : Plaques J D}
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

/-- Curvature bounds and voltage increment. -/
structure Lens (C : Scene S F) where
  b : ℝ
  w : S.Panel → ℝ
  V : C.Strings → ℝ

namespace Lens

variable (L : Lens C)

structure Steady (c₀ : ℝ) : Prop where
  harbor : 0 ≤ L.b
  bounded : ∃ K, ∀ x, |L.V x| ≤ K
  plateau : ∀ x, ∀ y ∈ C.ball x c₀, L.V y = L.V x

def fuse (W : C.Strings → EReal) (M : ℝ) (x : C.Strings) : ℝ :=
  clip M (W x) + L.V x

/-- Booklet following traps on anchor balls. May restrict attention to
positive sticker readings; may use a somewhat larger anchor.
-/
def Trap (h : Sticker P C.Strings) :=
  ∀ a x s, 0 < s → VG F.K s →
    ∃ B : Set C.Strings,
      (∀ y ∈ C.ball x s, 0 < h a y → y ∈ B) ∧
      (∃ s' > 0, B ⊆ C.ball x s') ∧
      (∃ d > 0, ∀ y ∈ B, C.ball y d ⊆ B) ∧
      (B.Nonempty → C.Booklet B (fun y => h a y - L.V y))

lemma trap {L : Lens C} {h : Sticker P C.Strings}
    (book : ∀ a x s, 0 < s → VG F.K s →
      C.Booklet (C.ball x s) (fun y => h a y - L.V y)) :
    L.Trap h := by
  intro a x s hs vg
  exact ⟨_,fun _ hy _ => hy, ⟨_,hs,Subset.rfl⟩,
    ⟨_,hs, fun _ hy _ hz => Scene.Near.trans hy hz⟩, fun _ => book a x s hs vg⟩

/-- Eligibility when challenging coverage of the bigger sticker,
given strike-off by the comparator. -/
def Shot (B : Booth P C.Strings) (h g : Sticker P C.Strings) (t δ ξ ν : ℝ) :=
  ∀ a W M, C.Wavy L.b L.w W →
    (∀ x, max (h a x) (max (g a x) 0) ≤ M + L.V x) →
    Challenge (h a) (g a) (L.fuse W M) δ →
    Admitted B a (h a) (L.fuse W M) t ξ ν

def Flashes (B : Booth P C.Strings) (h g : Sticker P C.Strings) (t : ℝ) :=
  ∀ δ > 0, ∃ ξ > 0, ∃ ν > 0, L.Shot B h g t δ ξ ν

end Lens

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
