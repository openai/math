module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiSchemeDefs
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffDefs
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-!
# Effective periods

Express the complex comparison in KZ format, for any de Rham class,
in any rational Betti basis. This will be used even *before* we know
how to find de Rham bases.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective

open Cell

class EDRPeriod : Prop where
  coordinates [HBFinite] : Can (
    EFIELD K,
    ALL s : K →+* ℂ, (INPUT a, exactC (s a)) ⟶ₑ
    ECELL K X,
    INPUT i : ℤ,
    ALL (ι : Type) [ERep ι], finData ι ⟶ₑ
    INPUT (b : Basis ι ℚ (X.HB (Sp.pt s) ℚ i)) (j : ι) (x : X.HD i),
    kz ((X.castBasis (Sp.pt s) i ℚ ℂ b).repr (X.period s i x) j))

attribute [effect] EDRPeriod.coordinates

end OAI.NumberTheory.Transcendence.Effective
