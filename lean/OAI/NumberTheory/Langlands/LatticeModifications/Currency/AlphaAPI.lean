module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued

/-!
# Sparse anchors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Emission Supply PIT Pair Illum Exchange Borealis DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab MvPolynomial Permafrost Stereo
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

section

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U}
  {π : T.Pulse} {e : Spool f U}

/-- XP yaw-width labels interpolate all polynomials up through the
Koszul dimension. For a batch, use the sum of node values. -/
def Anchors (u : T.XP e π) (s : Set (Pair.Batch u.hall)) : Prop :=
  ∀ p : MvPolynomial (Option T.F) ℝ, p.totalDegree ≤ T.F.light T.s →
    (∀ b ∈ s, (∑ᶠ k, eval (qr (u.O.label (b.term k).p)) p) = 0) → p = 0

end

class AlphaLaw : Prop where
  continues
      {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
      {I : Type} {U : UFrame I} {f : Starlight}
      [Serre.Available.{0}] [Db.Law]
      {T : Table g f U} {H : T.Sky} {e : Spool f U}
      (h : H.Issued) (u : T.XP e H.x) (y : T.Y e)
      {s} (a : Anchors u s) :
    Continues (T.pairX u y).batch s
  finite
      {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
      {I : Type} {U : UFrame I} {f : Starlight}
      [Serre.Available.{0}] [Db.Law]
      {T : Table g f U} {H : T.Sky} {e : Spool f U}
      (h : H.Issued) (u : T.XP e H.x) :
    ∃ s : Finset u.hall.ix, Anchors u (Pair.Batch.unit '' s)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
