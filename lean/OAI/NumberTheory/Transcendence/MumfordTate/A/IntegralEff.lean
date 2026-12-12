module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiSchemeDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Interface for integral basis algorithms on cells -/

@[expose] public section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective

local macro "BASE " R:ident ppSpace s:ident ", " t:term : term =>
  `(ERING $R, ALL $s:ident : (Sp $R).pt ℂ,
      (INPUT x, esaC (Scheme.pt.toRingHom $s x)) ⟶ₑ $t)

class IntegralEff : Prop where
  semiBasis : Can (BASE R s, ECELL R X, INPUT i, EFIN n,
    INPUT b : Basis n ℚ (X.HB s ℚ i), semi (X.IntegralBasis s i b))
  coords : Can (BASE R s, ECELL R X, INPUT i, EFIN n,
    INPUT b : Basis n ℚ (X.HB s ℚ i), ALL h : X.IntegralBasis s i b, getE (⇑h.coords))
  basis : Can (BASE R s, ECELL R X, INPUT i,
    FIND p : Σ n : ℕ, Basis (Fin n) ℚ (X.HB s ℚ i),
    X.IntegralBasis s i p.2)

attribute [effect] IntegralEff.semiBasis IntegralEff.coords

end OAI.NumberTheory.Transcendence.Effective
