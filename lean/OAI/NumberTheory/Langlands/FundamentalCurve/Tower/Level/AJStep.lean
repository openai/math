module

public import OAI.NumberTheory.Langlands.FundamentalCurve.IsAJStep.Step
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyQuad
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Straight.BoxEnergy
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Regularity on Lie stage tapes. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

open _root_.MeasureTheory Set
open scoped ENNReal

public theorem regular_triple_of [HaveMesh] [HaveTapeTransfer] [Arith.HaveTiltTrick]
    [ModesTheory.{0}] (h : (lie q).IsTape l) :
    l.Regular 0 ∧ (∀ f g, l.Regular f → l.Regular g → l.Regular (f+g)) ∧
      (∀ f, IsAJStep f → l.Regular f) := by
  obtain ⟨m,hm,p,h⟩ := ((isTape_lie _).mp h).2
  have iff (f : Profile q.G) :
      modeEnergy m.retainedᶜ m.law f.signal ≠ ∞ ↔ l.Regular f := by
    rw [← h.energy_ne_top, h.spectral_energy.eq_spectralEnergy
      f.signal.isSignal f.signal.nonneg]
    rfl
  have hz : l.Regular 0 := by
    rw [← h.energy_ne_top, Profile.signal_zero, Profile.coe_zero, h.isEnergy.zero]
    exact ENNReal.zero_ne_top
  have add (f g : Profile q.G) (hf : l.Regular f) (hg : l.Regular g) :
      l.Regular (f+g) := by
    rw [← iff] at hf hg ⊢
    rw [Profile.signal_add]
    simpa [modeEnergy, ← Pi.add_def] using spectralEnergy_add_ne_top _
      f.signal.integrable.ofReal g.signal.integrable.ofReal hf hg
  refine ⟨hz,add,?_⟩
  intro f hs
  induction hs with
  | zero => exact hz
  | add _ _ u v => exact add _ _ u v
  | @box x ℓ a s f _ hb ha hp he hf =>
    obtain ⟨D,γ,hb⟩ := hb
    obtain ⟨C,_,hc⟩ := Straight.box_energy (T := T) ⟨_,p⟩ hm D γ
    rw [← iff, show f.signal.toFun = _ from funext f.signal_apply, hf]
    exact ((hc hb measurableSet_Ioo (Subset.refl (Ioo x (x+ℓ))) Ioo_subset_Icc_self
      hp he ha).trans_lt ENNReal.ofReal_lt_top).ne

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
