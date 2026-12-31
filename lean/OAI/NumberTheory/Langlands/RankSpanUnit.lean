module

public import OAI.NumberTheory.Langlands.RankSpan
public import OAI.Combinatorics.Langlands.RankUnit

/-!
# Restricting a span to normalized intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

variable {L R : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice R] [Ranked R] [CutOK R]
  {x : L} {y : R}

/-- Restrict a rank-isometric embedding to normalized intervals with matched tops. -/
def RankHom.onUnit (f : RankHom L R) (hf : f.scale = 1) (e : f x = y) :
    RankHom (RankUnit x) (RankUnit y) where
  toFun u := ⟨f u.val, (f.monotone u.le).trans_eq e⟩
  map_sup' _ _ := RankUnit.ext (map_sup f.toBoundedLatticeHom ..)
  map_inf' _ _ := RankUnit.ext (map_inf f.toBoundedLatticeHom ..)
  map_top' := RankUnit.ext e
  map_bot' := RankUnit.ext (map_bot f.toBoundedLatticeHom)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' u := by
    rw [RankUnit.rk_eq, RankUnit.rk_eq]
    change rk (f u.val) / rk y = _
    rw [← e, f.rk_apply, f.rk_apply, hf, one_mul, one_mul, one_mul]

theorem RankHom.onUnit_val (f : RankHom L R) (hf : f.scale = 1) (e : f x = y)
    (u : RankUnit x) : (f.onUnit hf e u).val = f u.val := rfl

namespace RankSpan

variable (s : RankSpan L R)

/-- Restrict a partial isomorphism to normalized intervals (apex visible). -/
def onUnit (hx : s.Visible x) (e : s.send x = y) : RankSpan (RankUnit x) (RankUnit y) where
  Mid := RankUnit (s.lift x)
  src := s.src.onUnit s.src_scale hx.src_lift
  dst := s.dst.onUnit s.dst_scale e
  src_scale := rfl
  dst_scale := rfl

@[simp]
theorem onUnit_visible (hx : s.Visible x) (e : s.send x = y) (u : RankUnit x) :
    (s.onUnit hx e).Visible u ↔ s.Visible u.val := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact s.visible_src _
  · intro hu
    have hv : s.lift u.val ≤ s.lift x :=
      (s.src.le_iff_le (by simp) ..).mp (by rw [hu.src_lift, hx.src_lift]; exact u.le)
    exact ⟨⟨_, hv⟩, RankUnit.ext hu.src_lift⟩

theorem onUnit_send (hx : s.Visible x) (e : s.send x = y)
    {u : RankUnit x} (hu : s.Visible u.val) :
    ((s.onUnit hx e).send u).val = s.send u.val := by
  obtain ⟨v, rfl⟩ := (s.onUnit_visible hx e u).mpr hu
  rw [send_src]
  exact (s.send_src _).symm

end RankSpan

end OAI.NumberTheory.Langlands
