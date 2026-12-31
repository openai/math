module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eye
public import OAI.NumberTheory.Langlands.LatticeModifications.Empty
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # Geometry on a marker sector -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open Langlands
open Langlands.AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
    {w : List (Step n E)} (c : Mosaic w) {a : ℕ} {l : ℕ∞}

section
variable {t : ℕ∞} (r : MarkRange w a t l) (z : Postmark p k n σ a)
   [PostmarkAPI p k n E]

lemma open_select : OpenImm (c.select r z) :=
  (PostmarkAPI.open_peg z).base (c.sector_pb ..)

lemma closed_select : ClosedImm (c.select r z) :=
  (PostmarkAPI.closed_peg z).base (c.sector_pb ..)

lemma cover_select (x : (c.views p k σ a t l).Pt) :
    ∃ z : Postmark p k n σ a, x ∈ Set.range (ptMap (c.select r z)) := by
  obtain ⟨z,h⟩ := PostmarkAPI.cover _ _ (ptMap (c.peek p k σ r) x)
  exact ⟨z,by rw [(c.sector_pb ..).flip.range_ptMap]; exact h⟩
end


variable {t : ℕ} (r : MarkRange w a t l) (z : Postmark p k n σ a)

variable (p k σ) in
omit [Finite E] in
include r in
lemma finite_see [MarkerAPI p k n E] : FiniteMap (c.see p k σ a t l) :=
  (MarkerAPI.piece_branch r).finiteMap.base (c.views_pb ..)

variable (p k σ) in
include r in
lemma etale_see [Pristine p k n E] : Etale (c.see p k σ a t l) :=
  (Pristine.etale r.empty).base (c.sight_pb p k σ r)

variable [PostmarkAPI p k n E]

lemma finite_look [MarkerAPI p k n E] : FiniteMap (c.look r z) :=
  (c.closed_select ..).finiteMap.comp (c.finite_see _ _ _ r)

lemma etale_look [Pristine p k n E] : Etale (c.look r z) :=
  (c.open_select ..).etale.comp (c.etale_see _ _ _ r)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
