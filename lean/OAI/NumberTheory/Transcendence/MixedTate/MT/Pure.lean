module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.HodgeResult
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.Groups.Hodge.System

/-!
# Hodge comparison for mixed Tate systems

Via the Paper 1 comparison for geometric systems. For identification with
the mixed Tate motives, see also `IdentificationTheorem`.
-/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate.MTHodgeTheorem

open Groups MumfordTate

variable [HComparisonTheorem] (g : MTGeo)
variable {n : Type} [DecidableEq n] [Fintype n] {X : HSys n} {M : MHS n}

include g

private lemma group (x : IsMixedTate X) (h : X.HasMHS id M) :
    M.mt = X.group :=
  h.mt_eq.symm.trans (HComparisonTheorem.comparison (g _ _ _ _ x)).group_eq.symm

private lemma invariant (x : IsMixedTate X) (h : X.HasMHS id M) (v) :
    X.IsInvariant v ↔ M.IsHodge v := by
  rw [MHS.isHodge_iff_mt, RSys.isInvariant_iff_group, group g x h]

theorem assemblyStep : MTHodgeTheorem where
  mhs x := (HComparisonTheorem.comparison (g _ _ _ _ x)).mhs
  mt := group g
  fully_faithful x y h k f := by
    rw [← RSys.isInvariant_vec_iff, ← MHS.isHodge_vec_iff]
    exact invariant g (.tens (.dual x) y) (h.dual.tens k) _
  tensors x h v := (invariant g x h v).mpr

end OAI.NumberTheory.Transcendence.MixedTate.MTHodgeTheorem
