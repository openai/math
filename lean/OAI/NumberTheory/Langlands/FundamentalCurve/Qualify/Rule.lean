module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pre
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Feed
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Law

/-!
# The law before returning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {L : ℝ} {t : Tape B.P L} (r : Spring B t)

variable [JetLaw.API] [GermAPI] [IsDense B.R]
variable (v : Sight B.P D)
variable {A : B.R.N}

theorem pre_rule (clock : v.θ.1 = Multiplicative.ofAdd v.γ.time)
    (n : ℕ) (Z) (e : SeedExpr D A) :
    gap ⊤ ((pre s r n).eval Z e) = t.mult * v.col Z.1.profile (ext e) := by
  let a := r.M.sample
  let f := Z.1.profile (G := Unit)
  change _ = t.mult * v.col (f.pull 1) _
  rw [← Scroll.rule s v n a r.read r.action clock]
  have h : JetLaw.Law r.M.sample v.γ t.mult (stair t Z) f
      (r.send Z (A := A ⊗ₒ C)) :=
    JetLaw.API.phase r.ph r.full _ (port := .slot Z.1) (w := Z.2) (f := f)
      (show f ≤ f from le_rfl) (B.R.neutral_ofN (A ⊗ₒ C))
  refine Eq.trans ?_ (h e (Scroll.feed s n) (Scroll.ok s n a r.read))
  unfold SeedJet.eval
  congr 2
  have k : Tape.IsSlotKernel (stair t Z) Z.1 t.mult :=
    r.ph.label.slot_laws r.ph.tape _ _
  funext i
  cases i with
  | fixed X =>
    simp only [Scroll.feed, JetLaw.Input.globalCut, f, k.profile, AF.sub_bot, sup_bot_eq]
    rfl
  | jet => rfl
  | step =>
    simp only [Scroll.feed, JetLaw.Input.globalCut, f, k.inf, k.profile, bot_sup_eq]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
