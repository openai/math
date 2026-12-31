module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.TailsVia

/-! Mesh cost theorem for towers via the jump formula. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup Analysis.Langlands.Energy ArithmeticIntersections

theorem haveMesh_of [EnoughLocal] [WaveTheory.{0}] [MeshAPI] : HaveMesh where
  costs q hq a := by
    obtain ⟨A,hA,hT⟩ := Tower.omega_boxTail q 1
    obtain ⟨C,hC,H⟩ := MeshAPI.costs (max A a) (hA.trans (le_max_left ..))
    refine ⟨max A a, C, le_max_right .., hC, ?_⟩
    intro G _ _ _ _ _ m π p hm hπ hp
    let : Wave G := m.toWave
    have hw := HaveLevelWave.level hm
    refine H hw.finiteOffOne (hw.cost.pureJump (HavePureJump.level hm)) ?_ ?_
    · subst hp
      exact fun y ↦ let ⟨x,h⟩ := hq y; ⟨π x, h⟩
    · have h : Wave.Push π := HaveWave.proj hm hπ
      intro r hr hr'
      change Wave.omega G (boxTail p 1 r) ≤ _
      rw [h.boxTail_eq p 1 hr.le, hp]
      refine (hT r hr hr').trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left ..)
        (Real.log_nonneg ((one_le_div hr).mpr (by linarith)))

end OAI.NumberTheory.Langlands.FundamentalCurve
