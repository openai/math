module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Rule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.ReleasePrice
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Nat
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.ReleaseCross
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Wire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Loop.Ops

/-!
# Release through the Valise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open Cardinal Valise

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {L : ℝ} {t : Tape B.P L} (r : Spring B t)

variable {κ} (l : Loop B.R κ)
variable (j : l.ι → SeedJet t C)

def Stows : Prop :=
  ∀ Z {A Y}, Member D A Y →
    l.link (out t C Z A) (fun n => (pre s r n).jet Z Y) (fun i => (j i).jet Z Y)

theorem load : ∃ j, Stows s r l j := by
  have ex (Z A Y) (h : Member D A Y) := l.load (pre_fits s r Z h)
  choose! x hx using ex
  exact ⟨fun i => ⟨fun Z A Y => x Z A Y i⟩, fun Z A Y h => hx Z A Y h⟩

variable {s r l j}

theorem Stows.expr (h : Stows s r l j) (Z) {A} (e : SeedExpr D A) :
    l.link (out t C Z A) (fun n => (pre s r n).eval Z e) (fun i => (j i).eval Z e) := by
  induction e with
  | sup _ _ a b => exact l.sup a b
  | inf _ _ a b => exact l.inf a b
  | leaf x =>
    cases x with
    | fixed X => exact l.const _ (cyl t C Z X)
    | jet Y hy => exact h Z hy
    | step g => exact l.const _ _

variable (s r l)
variable [JetLaw.API] [GermAPI] [IsDense B.R]

include s r l in
theorem release (v : Sight B.P D) (clock : v.θ.1 = Multiplicative.ofAdd v.γ.time)
    (big : 𝔠 < κ) :
    Nonempty (Scene t C v) := by
  obtain ⟨j,h⟩ := load s r l
  refine ⟨⟨l.ι, l.F, l.ne, ?_, j, r.ph.tape, s.unit, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := l.big
    exact CardinalInterFilter.of_cardinalInterFilter_of_le _ (Order.succ_le_of_lt big)
  · intro Z A e
    apply l.gap_eq (l.const _ ⊤) (h.expr Z e)
    simp only [pre_rule s r v clock]
    exact tendsto_const_nhds
  · intro Z A A' p Y hy
    apply l.eq (h Z (p.member hy))
      (l.push (B := out t C Z A') _ (l.left _ (h Z hy)))
    exact fun n => pre_nat s r n Z hy p
  · intro Z Z' f hf A Y hy
    exact l.mono (l.push _ (h Z hy)) (h Z' hy) fun n => pre_forward s r n hf hy
  · intro A Y p k I J x y w hy hp cr
    have := r.ph.tape.places.spec hp
    exact loop_cross l (fun Z => h Z hy) (fun n => pre_cross s r n w hy hp cr)
  · intro Z A Y hy ry
    exact l.degree (h Z hy) (pre_price s r Z hy ry)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
