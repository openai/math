module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Vetted
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Salt
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Delivery

/-!
# Cargo

A fee on the slot's raw pose sites is cargo if it is uttered
at a depot supporting base-fee extension. This condition transfers
charges to the raw-site almanac. Depot and raw panel agree in marked readings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


namespace Floor

variable (Q : Floor r h e)

/-- A stencil fee purchasable after extending a unary province. -/
def Cargo (d : Bool) (f : s.q.Pair → ℝ) : Prop :=
  ∃ P u, Q.Depots d P u ∧ Worth.Grows s e.P P ∧
    ∃ a : P.O.Fee, P.O.Valid a ∧ f = a ∘ P.site s.q

/-- Panel on one slot in the raw almanac. -/
abbrev view (d : Bool) (f : s.q.Pair → ℝ) : h.Panel :=
  (Q.raw d).panel Q.D.epoch f

abbrev localFee (e : Eagle s Ω) (f : e.P.O.Fee) : s.q.Pair → ℝ :=
  f ∘ e.P.site s.q

variable {Q} {allows : Province l → Prop} {d : Bool}
  {f : s.q.Pair → ℝ}

lemma Cargo.small (c : Q.Cargo d f) : SmallFee f := by
  obtain ⟨_, _, dep, _, _, ha, rfl⟩ := c
  exact (dep.small ha).comp _

namespace Vetted

variable (v : Q.Vetted allows)
include v

lemma cargo (d) {f} (hf : e.P.O.Valid f) : Q.Cargo d (localFee e f) :=
  ⟨_, _, v.bonus.depots v.paid.toBasic d, Worth.grows_refl _ _, _, hf, rfl⟩


lemma cargo_of_salty (d) (s : Worth.Salty s e.P allows f) : Q.Cargo d f := by
  obtain ⟨P, y, g, a⟩ := s
  obtain ⟨u, d⟩ := v.warehouses d P y
  exact ⟨P, u, d, g, a⟩

variable {A : I → Tokens} {m : I → Marker}
variable [PrintingKit]

lemma receipt (z : PaidPage (wing r s d) A m) :
    (Q.raw d).Uses Q.D.epoch Q.W A ∧
    Affordable ((Q.raw d).coin r.U A) (h.cash (wing r s d) m) :=
  let i := (v.bonus.print d).west
  let t := (v.paid.good d).printing
  ⟨i.uses t z.toPlainPage, i.affordable t z⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Agreement up to light error at each paid word. -/
lemma agree {P u} (dep : Q.Depots d P u) {a} (ha : P.O.Valid a)
    (z : PaidPage (wing r s d) A m) :
    let x := (Q.view d (a ∘ P.site s.q)).on A
    let y := ((Q.atProvince d P u).panel a).on A
    (h.cash (wing r s d) m).Light x y ∧ (h.cash (wing r s d) m).Light y x :=
  let ⟨r, t⟩ := v.receipt z
  let raw := r.panel ((dep.small ha).comp (P.site s.q))
  let prov := dep.raw_charges v.paid z.toPlainPage ha
  ⟨raw.anti prov r t le_rfl, prov.anti raw r t le_rfl⟩

end Vetted
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
