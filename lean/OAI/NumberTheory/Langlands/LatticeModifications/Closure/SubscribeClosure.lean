module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subscribe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTExchangeAPI.ExchangeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.SwingRotate
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed

/-! Activation of the chamber-crossing laws on citrus sunset tables. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall

open AG AG.Space

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Crossing p l.ground.k S.n S.Emb]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k S.n S.Emb]
variable [WTProgram (l.roster Unit)]
variable [WTRotationAPI (l.roster Unit)] [WTExchangeAPI (l.roster Unit) guild]

theorem subscribe {s : Sunset l} {b : s.Tables} (r : Reservoir)
    (hb : b.Enamel r.citrus) : b.Subscribe := by
  let := haveLocale
  let := haveBridge
  have por := l.portrait Unit
  exact ⟨hb.wtReady por, hb.exchanges por guild r.citrus_mates, hb.turns por⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
