module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Loud

/-! Positive static activation criterion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo Pane


namespace Pane

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    (t : Trolley h M)

structure Wrap : Prop where
  day : Day t
  fire : Fire t
  loud : t.Safe → Fanfare.Loud t

end Pane

class PaneLaw : Prop where
  fiscal {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ} {fee : Qty → M → ℝ} :
    Market p s σ c → Free σ c fee → Fiscal σ c fee
  wrap {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ} {fee : Qty → M → ℝ} :
    Market p s σ c → Free σ c fee → c.Rented → Wrap c

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]

structure Opened (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t) (c : Trolley h M) : Prop where
  market : Pane.Market p s σ c
  rented : c.Rented
  wrap : Pane.Wrap c
  fiscal {fee} : Pane.Free σ c fee → Pane.Fiscal σ c fee

end OAI.NumberTheory.Langlands.LatticeModifications.Cache

