module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods

/-! # The factor of the rack realization -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT
open scoped Topology

/-- The T source on the realized rack scales, by the annual size limit. -/
class OvertoneLaw : Prop where
  ring :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
      {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
      {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}
      {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M} {q},
      h.ValidAt p s → t.Voucher t.hull → t.HotY q →
      ∃ r, Tendsto (annualSize t q) U.f (𝓝 r) ∧
        (∀ {b}, t.Realizes b → ∀ z ∈ F.cone.tube,
          (h.vX.P.price z).Factor (h.vX.P.price z) (b.T q).src.ob r)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
