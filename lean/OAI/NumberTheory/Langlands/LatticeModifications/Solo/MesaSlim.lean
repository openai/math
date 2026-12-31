module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Mesa.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin

/-!
# Rank (and width) trace without subpurchases or palette coverage

Suppose we're in the campaign with narrow palette, pulse bought
for that palette. Assume slightly more:

* there is some wider palette of the same slot with panel coverage;
* our palette supplies just one direction (linear span) represented by
  an interior width of the larger.

Then the same gap formula holds with price from the wider palette.

Like `Mesa`, via "middle" reception, after the first crossing
of the journey. There one may buy a pulse even on the wider palette,
pay there (thus authentically), and pull the meal back to the slimmer.
Thus **no** need to assume a horizontal pulse at the wider palette.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel
open AG AG.Space
set_option autoImplicit false


abbrev HemFee
    [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {R : Roster} {S : Wall.Shape R} (j : S.Flare)
    {A : Ordnance S} {F₀ F : Face} {d : Wall.Dial S F}
    (ν : A.D.Trace) (N : Set A.D.Stone)
    {I : Type} {T : Theme I} {x : Years K T} {U : UFrame I} {c : Seal.Mode}
    {m} (t : Narrow x) (b : x.Buttons) (s : ℕ → ℕ)
    (r : ℝ) (p : (A.alcove d).Bounty (x.venue U c F m))
    (E : (x.venue U c F₀ m).C.Obj → (x.venue U c F m).C.Obj) :=
  ∀
    [ChowBM R.k] [Biv (AG.Space R.k)] [Good (pt R.k)]
    [Orientation R.k]
    [MarkActionLaws R.p R.k R.n R.E]
    [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    [WTProgram R],
    j.Amber → Oriel.Resonant j d → ∀ (bal : A.D.Balanced ν),
    ∀ {e}, e ≤ j.base.profile.dim →
    WTProgram.State A d j.base.i j.m e →
    ∀ {w : (x.scene U F₀ m).seed.Obj}, Ordinary w →
    ∀ {y : ℚ}, 0 ≤ y →
    ∀ (α : MarkCH A.D.wtRep j.base.profile.word),
    Oriel.gap x U b s c F₀ m w (brow t m y) (p.income j.base.i j.m e α ∘ E) =
      ribbon j r y * ν.mean bal N
        (MarkCH.echo A.D.wtRep
          (MarkCH.act A.D.wtRep (Corr.transpose (j.made (j.base.profile.dim - e))) α))

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  (W : Palace S) [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)

structure MesaSlim : Prop where
  trace {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
      {k : Crown d} {G₀ G : Face} {j : ℕ} {a : ℚ} {mode : Seal.Mode}
      {s : Salon g} {σ : s.L.Seal} {K : Set S.clock.Color} {f : S.FanMap}
      (E : P.Brief z G j k c) (panel : P.CoversPanel G)
      {I J : Type} {U : UFrame I} {V : UFrame J} {q : U.Branch V} {w}
      (far : q.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i)
      {o} (punch : P.Punch D r s.pantry K G₀ j f o)
      (al : s.L.Aligned f σ)
      (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up)
      (thin : P.Thin G₀ G)
      [HaveLocale] :
    HemFee (U := U) (m := i.data) (F₀ := G₀) (c := mode)
      s.flare (P.l.trace Unit) (f.coin P.l)
      (P.seat.lights o I) (P.seat.dials I) (fun _ => S.clock.totalDim)
      P.vol⁻¹ (P.rankWage z G j k mode q w i) (P.rankEntry mode G₀ G i).obj
  width {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
      {k : Crown d} {G₀ G : Face} {j : ℕ} {a : ℚ} {mode : Seal.Mode}
      {s : Salon g} {σ : s.L.Seal} {K : Set S.clock.Color} {f : S.FanMap}
      (E : P.Brief z G j k c) (panel : P.CoversPanel G)
      {H : ℝ} (h : 1 ≤ H) {e' m} (act : P.ActDeck G e' m (fun _ => H))
      {o} (punch : s.pantry.Clear (o := P.out) D r K P.t G₀ j f o)
      (al : s.L.Aligned f σ)
      (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up)
      (thin : P.Thin G₀ G)
      [HaveLocale] :
    HemFee (U := frame) (m := m) (F₀ := G₀) (c := mode)
      s.flare (P.l.trace Unit) (f.coin P.l)
      (P.lights P.pol o (fun _ => H)) ((P.plate P.pol).buttons (fun _ => H))
      (fun _ => S.clock.totalDim)
      1 (P.widthWage z G j k mode h e' m) (P.widthEntry P.pol mode G₀ G H m).obj

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
