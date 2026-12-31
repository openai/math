module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Graft
import OAI.NumberTheory.Langlands.LatticeModifications.Pullback

/-! Branches over bounded maps as branches over the piece. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}

variable {w : List (Step n E)} {f : X ⟶ marked p k σ w}
namespace uBranch

variable (hf : marked.MapsBounded f a)

variable (t l) in
include hf in
def sprout : over t l f ⟶ piece p k σ w a t l :=
  map _ _ ((marked.piece ..).lift f (fun x => hf x)) rfl

omit [Finite E] in
lemma lower_sprout (i : u ≤ t) (e : m ≤ l) :
    IsPullback (sprout t l hf) (lowerOver f i e)
      (lowerOver _ i e) (sprout u m hf) :=
  .of_right (by
    erw [sprout, map_fst, sprout, map_fst]
    exact lowerOver_isPullback ..) rfl (lowerOver_isPullback ..)

variable (p k σ)
lemma piece_trim_pb (r : MarkRange w a t l) (r' : MarkRange w a u l) (i : u ≤ t) :
    IsPullback (root p k σ r) (lowerOver _ i (le_refl l)) (oak.trim _ _ _ _ _ _ i)
      (root p k σ r') := by
  refine .of_bot ?_ ?_ (root_pb _ _ _ r')
  · rw [lowerOver_project,returnLeg.lower_refl,Category.comp_id]
    exact root_pb _ _ _ r
  · apply oak.hom_ext
    · rw [Category.assoc, Category.assoc, root_clutch, ← Category.assoc (lowerOver ..),
        lowerOver_project, returnLeg.lower_refl,Category.comp_id]; rfl
    · rfl

variable {p k σ}

lemma shoot_trim_pb (r : MarkRange w a t l) (r' : MarkRange w a u l) (i : u ≤ t) :
    IsPullback (sprout t l hf ≫ root p k σ r) (lowerOver f i (le_refl l)) (oak.trim _ _ _ _ _ _ i)
      (sprout u l hf ≫ root p k σ r') :=
  (lower_sprout hf i le_rfl).paste_horiz (piece_trim_pb _ _ _ r r' i)


variable (p k σ) in
lemma piece_drop_pb (r : MarkRange w a t l) (e : l ≤ m) :
    IsPullback (lowerOver _ le_rfl e) (pieceProject p k σ w a t m)
      (project ..) (returnLeg.lower _ _ _ e) := by
  have eq : lowerOver _ le_rfl e ≫ root p k σ r =
      root p k σ (r.increase e) ≫ oak.drop _ _ _ _ e r.clutch := by
    apply oak.hom_ext
    · rfl
    · rw [Category.assoc, root_key, ← Category.assoc (lowerOver ..),
        lowerOver_fst, Category.assoc, lower_key]
      simp only [isoJet.lower_refl, Category.comp_id]
      rfl
  refine .of_right ?_ (lowerOver_project ..) (root_pb _ _ _ r)
  rw [eq, returnLeg.lower_clutch]
  exact (root_pb ..).paste_horiz (oak.drop_pb ..)

include hf in
lemma drop_pb (r : MarkRange w a t l) (e : l ≤ m) :
    IsPullback (lowerOver f le_rfl e) (project t m f)
      (project ..) (returnLeg.lower _ _ _ e) :=
  (lower_sprout hf le_rfl e).flip.paste_vert (piece_drop_pb _ _ _ r e)

end uBranch
end OAI.NumberTheory.Langlands.LatticeModifications
