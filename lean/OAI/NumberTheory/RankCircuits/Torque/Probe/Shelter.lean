/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Probe.Correct
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Denominator
public import OAI.NumberTheory.RankCircuits.Torque.Probe.PivotOk
public import OAI.NumberTheory.RankCircuits.Torque.Probe.OrderLaw
public import OAI.NumberTheory.RankCircuits.Freeze.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
set_option synthInstance.maxSize 4096


variable {z : Archive}
variable (T : Torch z) {s : Slot} {p : HPrime}

/-- Gauge values lift. -/
def Shelters (p : HPrime) : Prop :=
  ∀ d i, z.main.k.TensorUnit p (T.wave d i)

variable (hs : z.main.Live s) (hp : z.main.Has p)

lemma pivot_sea (s p) (k : Steps z) :
    z.main.FliesB s p .sep .sep (T.branch (T.pivot k)) :=
  z.main.fliesBSep ((T.pivot_ok k).okLocal p) s

include hs hp

lemma pivot_sep (k : Steps z) :
    (T.hot s p .sep (T.pivot k)).hom = z.main.brY s p .sep .sep (T.branch (T.pivot k)) := by
  apply z.main.pilotY_hom hs hp (by trop)
  refine ⟨pivot_sea .., _, pivot_sea T s p (-k), ?_⟩
  rw [← z.main.atPrime_mul, ← T.branch_mul, ← T.pivot_add, add_neg_cancel, T.pivot_zero,
    T.branch_one, z.main.atPrime_one]
