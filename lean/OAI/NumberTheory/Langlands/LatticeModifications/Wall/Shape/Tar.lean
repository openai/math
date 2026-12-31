module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Costume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Penthouse
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Perfect locality and descent on raw chambers
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Langlands

variable {R : Roster} (S : Shape R) (l : ℕ∞)

lemma castle_isAffine : IsAffine (S.castle l) := by
  induction l
  · exact S.castle_top_affine
  · exact S.castle_affine _

lemma table_isAffine : IsAffine (S.table l) := by
  induction l
  · exact S.table_top_affine
  · exact S.table_affine _

private lemma topfloor {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime]
    [ZeroCast k p] [PerfectRing k p] {X : Space k} (hx : IsAffine X) :
    IsAffine (X.onCore p) := by
  obtain ⟨_,⟨e⟩⟩ := hx.perfection p
  have := hx.isIso_corePerfection p
  exact ⟨_,⟨e ≪≫ (asIso (X.corePerfection p)).symm⟩⟩

lemma permit_affine : IsAffine (S.permit l) := topfloor _ (S.castle_isAffine l)

lemma atlas_affine : IsAffine (S.atlas l) := topfloor _ (S.table_isAffine l)

instance : PerfectLocal R.p (S.atlas l) :=
  inferInstanceAs (PerfectLocal R.p ((S.table l).onCore R.p))

instance : PerfectLocal R.p (S.permit l) :=
  inferInstanceAs (PerfectLocal R.p ((S.castle l).onCore R.p))

instance : Zariski (S.atlas l) := by
  have := (S.atlas_affine l).scheme
  infer_instance

instance : Zariski (S.permit l) := by
  have := (S.permit_affine l).scheme
  infer_instance

instance : Zariski (S.gd l).arr := by
  have : Zariski (S.patrol l).gd.arr :=
    inferInstanceAs (Zariski (S.permit l ×ₛ S.atlas l))
  exact Zariski.of_openImm (OpenImm.of_isIso (S.patrolMap l).arr)

instance : PerfectLocal R.p (S.gd l).arr := by
  have : PerfectLocal R.p (S.patrol l).gd.arr :=
    inferInstanceAs (PerfectLocal R.p (S.permit l ×ₛ S.atlas l))
  have h : IsPullback (S.patrolMap l).arr (S.patrolMap l).arr (𝟙 _) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  exact h.perfectLocal _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
