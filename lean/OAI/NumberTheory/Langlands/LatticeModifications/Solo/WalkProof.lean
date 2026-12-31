module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WalkPermit
public import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
import OAI.NumberTheory.Langlands.LatticeModifications.Walker
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam

/-!
# Walking support at appointments

An Era at either appointment gives bare traversability. Additionally,
given purchase of the yaw cut, use backing and torch alignment on any
eligible deck to earn a gap tour.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel _root_.CategoryTheory DG
set_option autoImplicit false

section

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {p : x.Buttons} {s : ℕ → ℕ}
  {A : S.Patch} {g F : Face}

open GapWalk

private lemma bareTour [BareLaw] [Theme.GrowLaw] (h : x.Ground (U := U) ⊤ p s A g F) :
    BareTour x U A g F where
  reach hi _ sub := ⟨_, h.landing sub hi.in_time 0, rfl⟩
  staffed hi c := ⟨inferInstanceAs (Finite ↥g),_,(bareLaw K c).base.bench (h.grown hi)⟩
  passport hi hj le c := h.passport (bareLaw K c).toBasicLaw hi hj le

private lemma gapTour [GapWalk.Law] {a} {t : Narrow x}
    (h : x.Ground (U := U) ⊤ p s A g F)
    (oath : Oath (U := U) ⊤ p s A g F a t) : GapTour x U p s A g F t := by
  constructor
  intro i j hi hj le c up y hy w ord C _ e χ charge
  obtain ⟨v, q, o⟩ := ordinary_seed
    (oath.backed (Oath.stand h hj)) (g.pack (width w))
  have yes : g.supports (width w) := w.1.property.width.supports
  refine ⟨v,o,?_⟩
  change Oriel.gap x U p s c g _ _ _ ((_ ≫ e).pull χ) = _
  rw [charge.pull_comp]
  exact (Law.rule h oath up).walk hi hj le ord o (q.trans yes.extend_pack).symm hy
    (charge.pull e)
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] [Desk W] [Gusts W] [Dust.ChartKit]
  [BareLaw] [Theme.GrowLaw] [GapWalk.Law]
  {D : Daylight S} {r : Reservoir} {c : Census}

theorem Port.walkPermit (b : Port W D r c) : WalkPermit W D r := by
  constructor
  · intro P v G ne sub H h
    have wide := (v.duty.actDeck_terminal sub ne h).wide
    exact bareTour ⟨(v.toFits.dawn v.duty.warm wide).sunrise ⊤, ne, sub⟩
  · intro P v G ne sub H h _ _ _ _ _ _ clear a ha
    have wide := (v.duty.actDeck_terminal sub ne h).wide
    exact gapTour (a := a) ⟨(v.toFits.dawn v.duty.warm wide).sunrise ⊤, ne, sub⟩
      ⟨fun deck =>
          b.backing v ha ⟨⟨ne,deck.over.toUnder,deck.covers⟩,deck.ok,wide⟩ clear,
        fun _ _ _ _ => P.aligns _ _ v.duty.warm.ready⟩
  · intro P v G ne sub I U _ _ _ _ _ _ paid a ha
    exact gapTour (a := a) ⟨(v.duty.dawn U).sunrise ⊤, ne, sub⟩
      ⟨fun deck =>
          b.rankBacking v ha ⟨⟨ne,deck.over.toUnder,deck.covers⟩,deck.ok⟩ paid,
        fun _ _ _ _ => P.seat.aligns _ v.duty.ready⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
