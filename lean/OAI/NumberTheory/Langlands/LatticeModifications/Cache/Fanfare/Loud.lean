module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
public import OAI.NumberTheory.Langlands.DG.Discrete

/-! # Positive cash tests for escorting a period -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter
open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]

/-- Countably many masks suffice to determine an endomorphism. -/
def Peals {M : Type*} {Y : Type*} [Category* Y] (a : Row M Y) : Prop :=
  ∃ s : Set M, s.Countable ∧ ∀ f g : a.tgt ⟶ a.tgt,
    (∀ m ∈ s, a.cash m ≫ f = a.cash m ≫ g) → f = g

/-- No negative obstruction for a pair of rows (corresponding ends). -/
def Clear {M : Type*} {Y : DGCat} (a b : Row M Y.Obj) : Prop :=
  Y.NoNeg a.src b.src ∧ Y.NoNeg a.tgt b.tgt

variable {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}

variable (t)

abbrev strikeS (v : h.seed) (p : h.tX.Packet) :=
  (t.hull.SAt p).eval (h.run.obj v)

abbrev strikeT (v : h.seed) (q : h.tY.Packet) :=
  (t.hull.T q).eval (h.run.obj v)

/-- Inputs needed from the lease and its positivity. -/
structure Loud : Prop where
  voucher : Nonempty (t.Voucher t.hull)
  realizes : t.Realizes t.rack
  tail (v) : h.tX.Tail (t.HotX v)
  pealS (v p) : t.HotX v p → Peals (strikeS t v p)
  clearS (v p v' p') : t.HotX v p → t.HotX v' p' →
    Clear (strikeS t v p) (strikeS t v' p')
  pealT (v q) : t.HotY q → Peals (strikeT t v q)
  clearT (v v' q) : t.HotY q → Clear (strikeT t v q) (strikeT t v' q)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
