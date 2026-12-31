module
public import OAI.Tactic.RelationalAlgebra.ColumnRewrite.Tables

/-!
Transfer lemmas for batching gathers over concatenated query columns.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.ColumnRewrite
open OAI.Tactic.SIMD

open Col
variable (w k m a : Nat)

section
variable (t : Col w) (x y : Col k)

theorem batchLookupL :
    Same a (lookup w k m t x) (drop 0 (lookup w k m t (cat a x y))) :=
  same fun _ hi => by simp [lookup, drop, cat, hi]

theorem batchLookupR (b) :
    Same b (lookup w k m t y) (drop a (lookup w k m t (cat a x y))) :=
  same fun i _ => by simp [lookup, drop, cat, show ¬ a + i < a by omega]

end

variable (t x y : Col w)

theorem batchRankL :
    Same a (rankCol w k m t x) (drop 0 (rankCol w k m t (cat a x y))) :=
  same fun _ hi => by simp [rankCol, drop, cat, hi]

theorem batchRankR (b) :
    Same b (rankCol w k m t y) (drop a (rankCol w k m t (cat a x y))) :=
  same fun i _ => by simp [rankCol, drop, cat, show ¬ a + i < a by omega]

theorem batchReadL :
    Same a (lookup w k m t (rankCol w k m t x))
      (drop 0 (lookup w k m t (rankCol w k m t (cat a x y)))) :=
  same fun _ hi => by simp [lookup, rankCol, drop, cat, hi]

theorem batchReadR (b) :
    Same b (lookup w k m t (rankCol w k m t y))
      (drop a (lookup w k m t (rankCol w k m t (cat a x y)))) :=
  same fun i _ => by simp [lookup, rankCol, drop, cat, show ¬ a + i < a by omega]

end OAI.Tactic.RelationalAlgebra.ColumnRewrite
