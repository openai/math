module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkRange
public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Basic loci, marker geometry API

`BasicMarkAPI`, `MarkerAPI`: propositions gathering rules. The
former includes the existence of a uniform radius, the latter does
not need it.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E} {w : List (Step n E)}
variable {a : ℕ} {t t' t'' l l' l'' : ℕ∞} {Y : Space k}

namespace uBranch

variable (p k σ w a t l) in
abbrev pieceProject : piece p k σ w a t l ⟶ uAtlas p k σ w l :=
  project t l _

end uBranch

open uBranch

variable (p k n E) in
/-- Geometry of `uBranch`. -/
class MarkerAPI : Prop where
  piece_branch {σ : Equiv.Perm E} {w : List (Step n E)} {a t : ℕ} {l : ℕ∞}
      (r : MarkRange w a t l) :
    Branch (pieceProject p k σ w a t l)
  atlas_cart {σ : Equiv.Perm E} {w : List (Step n E)} {a : ℕ} {t l m : ℕ∞}
      {Y : Space k} {f : Y ⟶ marked p k σ w}
      (hf : marked.MapsBounded f a) (r : MarkRange w a t l) (h : l ≤ m) :
    IsPullback (project t m f) (lowerOver f le_rfl h)
      (returnLeg.lower _ _ _ h) (project ..)
  refine {σ : Equiv.Perm E} {w : List (Step n E)} {a t t' : ℕ} {l : ℕ∞}
      {Y : Space k} {f : Y ⟶ marked p k σ w}
      (hf : marked.MapsBounded f a)
      (r : MarkRange w a t l) (r' : MarkRange w a t' l) (h : (t' : ℕ∞) ≤ t) :
    let g := lowerOver f h (le_refl l)
    FiniteMap g ∧ Etale g ∧ Function.Surjective (ptMap g)
  surj_full {σ : Equiv.Perm E} {w : List (Step n E)} {a : ℕ} {t l : ℕ∞}
      {Y : Space k} {f : Y ⟶ marked p k σ w}
      (hf : marked.MapsBounded f a) (r : MarkRange w a t l) :
    Function.Surjective (ptMap (lowerOver (t' := t) (l' := l) f le_top le_top))


namespace uAtlas
variable (p k σ w a l)

/-- Basic locus: image of the fully marked atlas. -/
def basic : Set (uAtlas p k σ w l).Pt :=
  Set.range (ptMap (uBranch.atlas p k σ w ⊤ ⊤ ≫ returnLeg.lower _ _ _ le_top))

end uAtlas

variable (p k σ w a) in
/-- A radius sufficient for marking on the basic locus. -/
def BasicBound : Prop :=
  uAtlas.basic p k σ w ⊤ ⊆ Set.range (ptMap (pieceProject p k σ w a ⊤ ⊤))

variable (p k n E) in
class BasicMarkAPI : Prop where
  bound (σ : Equiv.Perm E) (w : List (Step n E)) : ∃ a, BasicBound p k σ w a

namespace marked

lemma mapsBounded_piece : MapsBounded (marked.piece p k σ w a).ι a :=
  fun _ x => x.property

end marked

namespace BasicBound
variable (h : BasicBound p k σ w a)
include h

lemma mono {b : ℕ} (le : a ≤ b) : BasicBound p k σ w b := by
  intro y hy
  obtain ⟨x,rfl⟩ := h hy
  let i := (marked.piece p k σ w b).lift (marked.piece p k σ w a).ι
    (fun z => marked.piece_mono le z.property)
  let j : piece p k σ w a ⊤ ⊤ ⟶ piece p k σ w b ⊤ ⊤ :=
    pb.lift (pb.fst ..) (pb.snd .. ≫ i) (by
      exact (pb.isPullback _ (marked.piece p k σ w a).ι).w)
  exact ⟨ptMap j x, by rw [← ptMap_comp]; rfl⟩

lemma subset_range (t l : ℕ∞) :
    uAtlas.basic p k σ w l ⊆ Set.range (ptMap (pieceProject p k σ w a t l)) := by
  rintro y ⟨x,rfl⟩
  have hx : ptMap (uBranch.atlas ..) x ∈ uAtlas.basic p k σ w ⊤ := ⟨x, by simp⟩
  obtain ⟨z,e⟩ := h hx
  refine ⟨ptMap (lowerOver _ le_top le_top) z, ?_⟩
  rw [ptMap_comp _ _ x, ← e, ← ptMap_comp, ← ptMap_comp]
  exact congrArg (fun f => ptMap f z) (lowerOver_project _ _ _)

end BasicBound

namespace uBranch
variable [MarkerAPI p k n E]

lemma project_basic {f : Y ⟶ marked p k σ w} (hf : marked.MapsBounded f a)
    (r : MarkRange w a t l) (x : (over t l f).Pt) :
    ptMap (project ..) x ∈ uAtlas.basic p k σ w l := by
  obtain ⟨z,rfl⟩ := MarkerAPI.surj_full hf r x
  refine ⟨ptMap (pb.fst ..) z, ?_⟩
  rw [← ptMap_comp, ← ptMap_comp, lowerOver_project]
  rfl

end uBranch

namespace BasicBound

open Langlands

variable [MarkerAPI p k n E] (h : BasicBound p k σ w a)
include h

lemma basic_eq (r : MarkRange w a t l) :
    uAtlas.basic p k σ w l = Set.range (ptMap (pieceProject p k σ w a t l)) :=
  Set.Subset.antisymm (subset_range h _ _) (by
    rintro _ ⟨x,rfl⟩
    exact project_basic marked.mapsBounded_piece r x)


lemma preimage_basic (hl : MarkRange.start w a ≤ l) (le : l ≤ l') :
    ptMap (returnLeg.lower _ _ _ le) ⁻¹' uAtlas.basic p k σ w l =
      uAtlas.basic p k σ w l' := by
  have r := MarkRange.start_iff.mpr hl
  rw [basic_eq h r, basic_eq h (r.increase le)]
  exact (MarkerAPI.atlas_cart marked.mapsBounded_piece r le).range_ptMap.symm

end BasicBound
end OAI.NumberTheory.Langlands.LatticeModifications

