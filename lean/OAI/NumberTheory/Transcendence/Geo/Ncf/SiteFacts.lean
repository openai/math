module

public import OAI.NumberTheory.Transcendence.Geo.Katz.LogConn
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Log
public import OAI.NumberTheory.Transcendence.Geo.Log.PolyForm
public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec

/-!
# Sheaf inputs on a normal crossings family
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence

open LogFam LogSch

class NcfSiteFacts : Prop where
  span {R : Type} [CommRing R] {d : R[X]}
      (h : NcfBase (Sp.map C) (polyIdeal d)) (hd : d.Separable)
      (x : Sp R[X]) (v : ((polyProjection d).family.diff.stalk x).Omega) :
    ∃ a : (Sp R[X]).Os x, a • polyForm d x () = v
  smoothness {R : Type} [CommRing R] [IsNoetherianRing R]
      {ι : Type} [Fintype ι] {m : ι → ℕ} {d : R[X]} {Y : Scheme.{0}}
      {f : Y ⟶ Sp R[X]} {V : ι → Y.IdealSheafData}
      (h : Ncf (Sp.map C) (polyIdeal d) m f V) (hd : d.Separable) :
    h.logFam.FlatFamily ∧ h.logFam.Unimodular (polyProjection d) (polyForm d)
  twist {ι : Type} [Fintype ι] {m : ι → ℕ} {d : ℂ[X]} {Y : Scheme.{0}}
      {f : Y ⟶ Sp ℂ[X]} {V : ι → Y.IdealSheafData}
      (h : Ncf (Sp.map C) (polyIdeal d) m f V) (hd : d.Separable)
      (z : ℂ) (hz : d.eval z = 0) (s : ℂ)
      (hs : (s / (derivative d).eval z).re ∉ Set.Ico 0 1) :
    h.logFam.TwistExact (polyProjection d) (polyForm d)
      (spScalars ℂ[X] (Polynomial.X - C z)) (spScalars ℂ[X] (C s))

end OAI.NumberTheory.Transcendence
