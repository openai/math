module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SeedRecovery
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Arc

/-! Geometry on the external ray; uses the stronger AnnularComparison operand and step lemmas. -/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds.Study

open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r)
    (b : Cast r) (θ : Torus)

private abbrev leg (n) (u v : ℝ) : AuxiliaryCompletion F.C F.Bin (s.lab n) :=
  AuxiliaryCompletion.put F.Bin (TorchScene.edge F n (s.mode n) s.partition u v)

private theorem leg_sq (u v) :
    dist (s.peak b θ) (s.leg b.n u v)^2 =
      dist (s.peak b θ) (s.edge b.n)^2 + dist (s.edge b.n) (s.leg b.n u v)^2 := by
  unfold peak edge leg
  simp only [TorchScene.edge, TorchScene.peak, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO]
  conv_rhs => rw [dist_pack_right, dist_pack_right, dist_pack_right, dist_pack_left]
  exact AnnularComparison.Rect.operand_sq _ _
    ((AuxiliaryCompletion.balanced_put ..).mpr (F.stepRead_balanced ..)) _

theorem throw_sq (t : ℝ) :
    dist (s.peak b θ) (s.throw b.n t)^2 =
      dist (s.peak b θ) (s.edge b.n)^2 + dist (s.edge b.n) (s.throw b.n t)^2 :=
  s.leg_sq ..

theorem ruler (hk : 1 < F.k) (h : 0 ≤ s.J) (h' : 0 ≤ s.J') : s.MeshScale where
  right b θ := by
    rw [dist_comm, dist_comm (s.o b.n), add_comm]
    rw [show s.o b.n = s.leg b.n 0 0 by simp only [o,TorchScene.o,leg,TorchScene.edge,F.stepRead_zero]]
    exact s.leg_sq ..
  amp n := by
    rw [amp, div_pow, uMac_sq hk.le, TorchScene.amp, F.stepRead_sq_zero _ _ h h', F.unit_sq]
    have := Real.log_pos hk
    have : 0 < F.k := zero_lt_one.trans hk
    field_simp

theorem shorten (n) (h : 0 ≤ s.J) (h' : 0 ≤ s.J')
    (t : unitInterval) (ht : 0 < (t : ℝ)) :
    s.edge n = chord (s.o n) (s.throw n t) t := by
  rw [o, edge, throw, ← AuxiliaryCompletion.put_chord,
    TorchScene.o, TorchScene.edge, TorchScene.edge, ← pack_chord_right, ← pack_chord_left,
    F.stepRead_shorten _ _ (div_nonneg h ht.le) (div_nonneg h' ht.le),
    mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']

theorem recoup_eq (n) (t) :
    s.recoup n θ t = chord (s.moved n θ) (s.throw n t) t :=
  AuxiliaryCompletion.put_chord ..

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds.Study
