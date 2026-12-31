module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating.Tuning
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Pair-sequence squeeze

Cargo panels satisfy spring-green at the slot. Thus manifest prices
are squeezed, for any two white widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


omit [Field F] [NumberField F] in
lemma Gates.mild (g : Gates r) : Pillar.Mild r where
  pad := zero_le_one.trans g.pad.le
  lax := by
    intro A B h
    rw [g.trim]
    exact fun t => t.mono h
  union := by
    rw [g.trim]
    exact fun _ _ a b => a.union b

namespace Floor
variable [PeriodKit] [Pillar.SpringKit]
variable {Q : Floor r h e} {d : Bool}

lemma Operating.green (o : Q.Operating) {P u}
    (dep : Q.Depots d P u) {a} (ha : P.O.Valid a) :
    h.Green (wing r s d) ((Q.atProvince d P u).panel a) :=
  Pillar.SpringKit.green (dep.good.warm o.basic.deep)
    (.of_forall fun i => (o.aboard.furnished i).toGood)
    (o.gates.wing_gates d).mild dep.honest.mix (PeriodKit.sound dep.good).promotes a ha

namespace Vetted
variable [PrintingKit]
variable {allows : Province l → Prop}
variable (v : Q.Vetted allows)
include v

set_option backward.isDefEq.respectTransparency.types false in
lemma green {f} (c : Q.Cargo d f) :
    h.Green (wing r s d) (Q.view d f) where
  sal := (Q.raw d).panel_sal _ _

  dense x hx A m z := by
    obtain ⟨_, _, dep, _, _, ha, rfl⟩ := c
    obtain ⟨b, b0, k⟩ := (v.operating.green dep ha).dense x hx A m z
    exact ⟨b, b0, k.trans (v.agree dep ha (.ord z)).2⟩
  weeds x y hx hy := by
    obtain ⟨_, _, dep, _, _, ha, rfl⟩ := c
    have k := v.operating.green dep ha
    exact .mono _ _ k.sal k.sal
      (fun _ _ z => (v.agree dep ha (.ord z)).1)
      (fun _ _ z => (v.agree dep ha (.ord z)).2)
      (k.weeds x y hx hy)

lemma sticks {a b t} (m : Q.Manifest d a b t) : Q.Sticks a := by
  have := v.operating.ci
  intro x y
  exact (v.bonus.print d).gross.squeeze (v.operating.coupled d) m.small
    (fun j => ⟨m.good j, v.green (m.west j), v.green (m.east j)⟩)
    (m.source.sample v.operating.basic y)
    (m.source.entail v.operating.basic x)

lemma stable (w : Worth.Detector r Q.D e Q.Z allows) : Q.Stable where
  toll d _ hb := by
    obtain ⟨_, m⟩ := v.manifest_toll d hb .zero
    exact v.sticks m
  coupon hj _ hb :=
    (v.manifest_coupon w hj hb false .zero).mono fun _ h a => by
      obtain ⟨_, m⟩ := h a
      exact v.sticks m

end Vetted
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
