module

public import OAI.NumberTheory.Langlands.LatticeModifications.PieceBranch
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.AG.Geom
import OAI.NumberTheory.Langlands.AG.SpaceNear
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-! Proofs of MarkerAPI and PointMarkerAPI. -/

public section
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

open Langlands

section
variable [IntegralLang p n E] (hf : marked.MapsBounded f a)
  (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
include hf

lemma refine_alg (r : MarkRange w a t l) (s : MarkRange w a u l) (i : t ≤ u) :
    Function.Surjective ((lowerOver f i (le_refl l)).app (A := CommAlgCat.of k K)) := by
  have := ZeroCast.algebra k K p
  have := ZeroCast.charP K p
  intro x
  obtain ⟨y,hy⟩ := oak.trim_alg p k n σ a l r.pos i s.clutch K
    ((sprout _ _ hf ≫ root p k σ r).app x)
  obtain ⟨z,-,e⟩ := (shoot_trim_pb hf s r i).exists_app _ _ hy
  exact ⟨z,e⟩

lemma lower_alg (r : MarkRange w a t l) (s : MarkRange w a u m) (i : t ≤ u) (e : l ≤ m) :
    Function.Surjective ((lowerOver f i e).app (A := CommAlgCat.of k K)) := by
  intro x
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  have h := (returnLeg.lower_zar _ _ e ((project ..).app x)).localRing
  rw [Space.map_id] at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨y,rfl,-⟩ := (drop_pb hf r e).exists_app _ _ ha.symm
  obtain ⟨z,rfl⟩ := refine_alg hf K (r.increase e) s i y
  exact ⟨z,congrArg (·.app z) (lowerOver_lowerOver _ i le_rfl le_rfl e).symm⟩

lemma lower_pt (r : MarkRange w a t l) (s : MarkRange w a u m) (i : t ≤ u) (e : l ≤ m) :
    Function.Surjective (ptMap (lowerOver f i e)) := by
  intro x
  obtain ⟨K,_,_,_,_,_,x,rfl⟩ := pointAlgPerfect p x
  obtain ⟨y,rfl⟩ := lower_alg hf K r s i e x
  exact ⟨point y ⊥,rfl⟩

end
end uBranch

open uBranch

section

variable [IntegralLang p n E] [LangAPI k] [TargetLocal (k := k) FiniteMap]
  [PostmarkAPI p k n E] [FringeLaw p k n]
  [BranchGeometryAPI k] [TargetLocal (k := k) Branch]
  [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]

lemma markerAPI (bu : ∀ (σ : Equiv.Perm E) (w : List (Step n E)) (l : ℕ),
    BRep (uAtlas.foot p k σ w l)) : MarkerAPI p k n E where
  piece_branch := piece_branch (bu _ _)
  atlas_cart hf r e := (drop_pb hf r e).flip
  refine {σ w a t t' l _ _} hf r r' i := by
    obtain ⟨f,e⟩ := oak.trim_geo p k n σ a l r'.pos i r.clutch
    have sq := shoot_trim_pb hf r r' i
    exact ⟨f.base sq,e.base sq, lower_pt hf r' r i le_rfl⟩
  surj_full hf r := lower_pt hf r .top le_top le_top


end

set_option backward.isDefEq.respectTransparency.types false in
lemma pointMarkerAPI [MarkerAPI p k n E] [IntegralLang p n E] :
    PointMarkerAPI p k n E where
  lift_full {K _ _ _ σ w a t l} r d hd := by
    let x : piece p k σ w a t l (CommAlgCat.of k K) := ⟨(d,⟨_,hd⟩), rfl⟩
    obtain ⟨y,h⟩ := lower_alg marked.mapsBounded_piece K r .top le_top le_top x
    exact ⟨(pb.fst ..).app y, congrArg (fun z => z.val.1) h⟩
  basic_iff {K _ _ _ σ w a t l} r b x q := by
    refine ⟨fun hx => ?_, fun ⟨y,e⟩ => e ▸
      show ptMap (project ..) (point y q) ∈ _ from project_basic marked.mapsBounded_piece r _⟩
    let d := MarkRange.threshold w a
    have s : MarkRange w a d l := MarkRange.start_iff.mpr r.start_le
    rw [b.basic_eq s] at hx
    have f : FiniteMap (pieceProject p k σ w a d l) := (MarkerAPI.piece_branch s).finiteMap
    obtain ⟨y,h⟩ := f.proper.finiteType.locallyFiniteType.exists_lift_geom (ofPoint x)
      (point (𝟙 _) q) (show ptMap (ofPoint x) _ ∈ _ by rw [ptMap_point]; simpa using hx)
    have e : (pieceProject ..).app (y.app (𝟙 _)) = x := by
      simpa using congrArg (·.app (𝟙 _)) h
    obtain ⟨z,hz⟩ := refine_alg marked.mapsBounded_piece K s r r.path (y.app (𝟙 _))
    rw [← hz, ← comp_app, lowerOver_project,returnLeg.lower_refl,Category.comp_id] at e
    exact ⟨z,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications
