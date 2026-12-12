module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.LocalRow
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Stitching
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost

/-!
Local row bookkeeping: variations on `SetupProof` via `Bunt` and
on `Test.surj`, respectively. (Now reused there via routes;
`SetupProof` via `LocalRow`, surjectivity via rank part for slice.)
-/

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open Puiseux Real

public theorem rank_weighted
    {M Y} {Q C J K : Type} [Fintype Q] [Fintype C] [Nonempty C] [Field K]
    (T : Test M Y Q C J K)
    {F : Type} [Field F] (f : Puiseux J K → F) (w : C → F)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hw : ∀ c, w c ≠ 0) :
    (stitch M Y (fun i c => w c • (T.block i c).map f)).rank =
      Fintype.card (Q × M.port) := by
  classical
  let A := stitch M Y (fun i c => w c • (T.block i c).map f)
  let y (z : Q × M.port) : (bands M Y C).port := ((fun _ => T.pivot z.1), z.2)
  have h : A.submatrix id y = Matrix.diagonal (fun x => w (T.pivot x.1)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [A, y, Matrix.submatrix_apply, id_eq, stitch_sync _ _ _ T.nonempty, T.pivoted',
      Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · by_cases h' : a = b <;> simp [h,h',h0,h1,Matrix.one_apply]
    · simp [h,h0]
  apply A.rank_le_card_height.antisymm
  simpa [h, Matrix.rank_diagonal, hw] using A.rank_submatrix_le id y

public theorem unladen : LocalRow := by
  classical
  intro M Y Q C J K _ _ _ _ _ T
  constructor
  · intro e v σ m b h hm hb hh hg
    have g (i c) : Pole m (T.block i c) ∧ Guard e m v σ b h (T.block i c) := by
      by_cases hc : c ∈ Set.range T.pivot
      · obtain ⟨j,rfl⟩ := hc
        have q : Quote e v σ h m b (T.block i (T.pivot j)) := by
          rw [T.pivoted']
          split
          · exact quote_one.mono le_rfl hh hm hb
          · exact quote_zero
        exact ⟨q.pole,q.bulk.guard⟩
      · exact hg i c hc
    exact ⟨(pole_stitch T.nonempty).mpr (fun i c => (g i c).1),
      guard_stitch T.nonempty (fun i c => (g i c).2)
        (fun hv => by
          rw [ite_eq_left hv, exp_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
        (fun hv => by rw [ite_eq_right hv, add_zero])⟩
  · intro F _ f w h0 h1 hw
    exact T.rank_weighted f w h0 h1 hw

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
