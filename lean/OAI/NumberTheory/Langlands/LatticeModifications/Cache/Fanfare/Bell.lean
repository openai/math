module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher
public import OAI.NumberTheory.Langlands.Price.Factor

/-! # The size and extension of T.src -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter
open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]

variable {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}

variable (t)

open scoped Topology

def annualSize (q : h.tY.Packet) (i : I) : ℝ :=
  (x i).bench.rank ((x.machine m).value (t.wy q) i)

/-- The activated T source is (up to enhanced isomorphism) given by
a functor on X with the same scale at every price. -/
def Tolls (a : h.Hull M) (q : h.tY.Packet) : Prop :=
  ∃ (b : Enh h.X h.X) (r : ℝ),
    Nonempty (b.comp h.j ≅ (a.T q).src) ∧
    Tendsto (annualSize t q) U.f (𝓝 r) ∧
    ∀ z ∈ F.cone.tube, (h.vX.P.price z).Factor (h.vX.P.price z) b.ob r ∧
      (h.vX.P.price z).MapBounded (h.vX.P.price z) b.h

/-- Tolls criterion for a voucher; no safety or price conditions on
the hull itself. -/
class BellLaw : Prop where
  tolls :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
      {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
      {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}
      {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M} {a : h.Hull M} {q},
      h.ValidAt p s → t.Voucher a → t.HotY q → Tolls t a q

end
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
