module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteRegime

/-! # Mixed deck measurement -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.CategoryTheory DG
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
section
variable (s : Siting W) (G₀ : Face)

/-- A width position with deck prepared at the indicated palette. -/
structure Mixer where
  deck : Deck Rush.frame
  m : (s.P.script.theme Rush.Index).Records
  H : ℝ
  wide : 1 ≤ H
  act : s.P.ActDeck G₀ deck m (fun _ => H)
  wa : s.P.act.Warranty W.shop s.P.l (W.fleet s.P.p)

variable {s G₀}
namespace Mixer
variable (z : Mixer s G₀)

abbrev foyer : Union.Foyer s.P Rush.Index :=
  ⟨z.wa, Rush.frame, z.deck, G₀, z.m, z.H⟩

lemma arena : Arena s z.foyer := ⟨z.wide,z.act⟩

/-- Anchor the mixed reading to a pad at a maximal tempo. -/
structure Anchor where
  i : s.Lead
  fit : (s.P.target Rush.Index).Fits ⊤ G₀ s.P.face i
  mem : i.card ∈ z.deck
  latest b : b ∈ z.deck → b.tempo ≤ i.tempo
  agree : Theme.Agree {i.card} i.data z.m

variable {z} (a : z.Anchor)

abbrev Anchor.pad : Dolly s G₀ :=
  ⟨z.wa, a.i, z.H, z.wide, a.fit⟩

variable [Serre.Available.{0}]

abbrev Anchor.incl (mode : Seal.Mode) :=
  z.foyer.years.next Rush.frame mode G₀ a.i.data G₀ z.m

end Mixer

end

variable [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)
  (s : Siting W) {G₀ : Face}
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  (K : Set S.clock.Color)

  (z : Mixer s G₀)

/-- Rule at an anchor and proxy: charges can be taken compatibly;
the formula holds for any such charge. -/
structure Anchored (a : z.Anchor) {j} (h : a.pad.Authorizes j)
    (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) : Prop where
  iso : IsIso (a.incl mode)
  take : ∃ salary, z.foyer.Takes (c := mode) salary ∧
    salary ∘ (a.incl mode).obj = a.pad.salary h k mode C α
  poster (salary) (takes : z.foyer.Takes (c := mode) salary)
      (eq : salary ∘ (a.incl mode).obj = a.pad.salary h k mode C α) :
    Poster D r s K z.foyer mode salary (fun vol => (z.H / vol) • salary) C α

structure Mixed : Prop extends Staged D r s K z.foyer where
  anchor : Nonempty z.Anchor
  law (a : z.Anchor) {j} (h : a.pad.Authorizes j)
    (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    Anchored D r c s K z a h k mode C α

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
