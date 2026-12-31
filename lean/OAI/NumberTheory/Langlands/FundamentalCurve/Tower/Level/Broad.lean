module

import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Refine

/-!
# Specialization of displacement to regular steps

And more generally any regular profiles (assuming sum regular).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
variable {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}


/-- Scope of the grade jet. Regularity of sums available at a Lie level;
here assume explicitly. -/
theorem broad_grade [JetLevelAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    (hl : (lie q).IsTape l)
    {a p : Profile q.G} {w : ℝ}
    (ha : l.Regular a) (hap : l.Regular (a + p))
    (broad : (a+p).mass < w) :
    l.slots.GOK w a (a+p) where
  left := ⟨hl.firm ha,
    .inl ((Profile.mass_le_mass le_self_add).trans_lt broad)⟩
  right := ⟨hl.firm hap, .inl broad⟩
  le := le_self_add

open _root_.MeasureTheory TimeGroup

variable [B.R.NeutralTensor]

/-- The displacement footprint uses closed essential support and moment
of increment. -/
theorem broad_data (l : t.Label q.G)
    (w : ℝ) (a p : Profile q.G) (cp : LowerSemicontinuous p.toFun) :
    let s := (lie q).slotSweep l w a (a+p)
    s.factor = t.mult * p.moment ∧
    s.thick = p.toFun ∧
    s.foot = { z | ∀ U, IsOpen U → z ∈ U → 0 < kappa q.G (U ∩ {y | 0 < p y}) } := by
  refine ⟨by simp [slotSweep], by simp [slotSweep], ?_⟩
  simp only [slotSweep, add_tsub_cancel_left]
  ext z
  constructor
  · intro h U o hz
    obtain ⟨x,u,h⟩ := mem_closure_iff.mp h U o hz

    exact (o.inter (cp.isOpen_preimage 0)).measure_pos _ ⟨x,u,(p.nonneg_apply x).lt_of_ne' h⟩
  · intro h
    refine mem_closure_iff.mpr fun U o hz => ?_
    obtain ⟨x,u,h⟩ := nonempty_of_measure_ne_zero (h U o hz).ne'
    exact ⟨x,u,(show 0 < p x from h).ne'⟩

theorem Sweep.torsion {L : T.Level} (s : L.Sweep) (X) [h : IsTorsion X] :
    IsTorsion (s.jet.c X) :=
  ⟨(s.jet.g.map_isZero h.zero).of_iso (s.jet.fiber.app X)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
