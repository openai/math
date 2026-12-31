module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Squall
public import OAI.NumberTheory.Langlands.UFrame.Branch.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeSalary
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin

/-!
# Wage cost qualification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false
open DG _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  [Db.Law]
  (c : Census)
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)]
  [WTProgram s.roster]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

/-- Wage cost qualification at an apparatus, all its qualified years and
appointments (including *via widths*), on any middle salary, rich or slim
or slim via a rank proxy. -/
structure Rime : Prop where
  earnsAgain (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J} [U.CI]
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w)
      (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
      (att : s.P.seat.sys.Attained)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)
      {r} (q : b.Replay w r) :
    Cryos.Squall (W.hall.globe s.P.seat.dress) mode s.P.ask s.G s.P.face i
      s.P.seat.dress.m.wire
      (rankSalary s k mode b w i C α)
      (fun a ↦ rankSalary s k mode (b.weft (r a)) (b.weftWidth w (r a)) i C α)
      (mid S)
  thinAgain (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J} [U.CI]
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w)
      (G₀ : Face) (th : s.P.Thin G₀ s.G)
      (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
      (att : s.P.seat.sys.Attained)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)
      {r} (q : b.Replay w r) :
    Cryos.Squall (W.hall.globe s.P.seat.dress) mode s.P.ask G₀ s.P.face i
      s.P.seat.dress.m.wire
      (rankSalary s k mode b w i C α ∘ (s.P.rankEntry mode G₀ s.G i).obj)
      (fun a ↦ rankSalary s k mode (b.weft (r a)) (b.weftWidth w (r a)) i C α ∘
         (s.P.rankEntry mode G₀ s.G i).obj)
      (mid S)
  proxyAgain (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J} [U.CI]
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w)
      (G₀ : Face) (th : s.P.Thin G₀ s.G)
      (small : (s.P.patch I).Fits ⊤ G₀ s.P.face i)
      {j : s.P.SeatPad U}
      (fit : (s.P.patch I).Fits ⊤ s.G s.P.face j)
      (le : i.tempo ≤ j.tempo)
      (att : s.P.seat.sys.Attained)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)
      {r} (q : b.Replay w r) :
    let walk := (bareDepot W.bg.N.op mode).walk
      (s.P.seat.years I) (s.P.patch I) G₀ s.P.face i j
    Cryos.Squall (W.hall.globe s.P.seat.dress) mode s.P.ask G₀ s.P.face i
      s.P.seat.dress.m.wire
      (rankSalary s k mode b w j C α ∘ (walk ≫ s.P.rankEntry mode G₀ s.G j).obj)
      (fun a ↦ rankSalary s k mode (b.weft (r a)) (b.weftWidth w (r a)) j C α ∘
         (walk ≫ s.P.rankEntry mode G₀ s.G j).obj)
      (mid S)

namespace Rime

variable {c s}

-- Forgetting the replay witness
variable (self : Rime c s) (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
  {I J : Type} {U : UFrame I} {V : UFrame J} [U.CI]
  {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
  (far : b.Far w)
include self up far

lemma earns (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
    (att : s.P.seat.sys.Attained)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    Cryos.Gale (W.hall.globe s.P.seat.dress) mode s.P.ask s.G s.P.face i
      s.P.seat.dress.m.wire
      (rankSalary s k mode b w i C α)
      (mid S) := by
  obtain ⟨_, q⟩ := far.exists_replay
  exact (self.earnsAgain k up far fit att C α q).gale

lemma thin (G₀ : Face) (th : s.P.Thin G₀ s.G)
    (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
    (att : s.P.seat.sys.Attained)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    Cryos.Gale (W.hall.globe s.P.seat.dress) mode s.P.ask G₀ s.P.face i
      s.P.seat.dress.m.wire
      (rankSalary s k mode b w i C α ∘ (s.P.rankEntry mode G₀ s.G i).obj)
      (mid S) := by
  obtain ⟨_, q⟩ := far.exists_replay
  exact (self.thinAgain k up far G₀ th fit att C α q).gale

lemma proxy (G₀ : Face) (th : s.P.Thin G₀ s.G)
    (small : (s.P.patch I).Fits ⊤ G₀ s.P.face i)
    {j : s.P.SeatPad U}
    (fit : (s.P.patch I).Fits ⊤ s.G s.P.face j)
    (le : i.tempo ≤ j.tempo)
    (att : s.P.seat.sys.Attained)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    let walk := (bareDepot W.bg.N.op mode).walk
      (s.P.seat.years I) (s.P.patch I) G₀ s.P.face i j
    Cryos.Gale (W.hall.globe s.P.seat.dress) mode s.P.ask G₀ s.P.face i
      s.P.seat.dress.m.wire
      (rankSalary s k mode b w j C α ∘ (walk ≫ s.P.rankEntry mode G₀ s.G j).obj)
      (mid S) := by
  obtain ⟨_, q⟩ := far.exists_replay
  exact (self.proxyAgain k up far G₀ th small fit le att C α q).gale

end Rime

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
