module

import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Strip

/-! # A layout-independent sale condition -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Filter
open Emission PIT Emission.Projector

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {P : Projector x y b}

variable {c d : Grain (fun _ : I => K)}

def Sold (P : Projector x y b) (c d : Grain (fun _ : I => K))
    (f : Shoot x.M (x.grain c) (x.grain d))
    (k : Shoot y.M (y.grain (rep b.base c)) (y.grain (rep b.base c)))
    (g : Shoot y.M (y.grain (rep b.base c)) (y.grain (rep b.base d))) : Prop :=
  ∃ p : y.Peg (rep b.base c), k = y.pure p ∧ P.scope.Sail c.atom d.atom f p g

theorem sold_sale {f : x.Arrow c d} (a : P.Sale f) :
    Sold P c d f.shoot a.den.shoot a.num.shoot :=
  ⟨a.peg,rfl,a.sail⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- As Band.tolls_sale, not requiring arrow legality on this layout. -/
theorem Sold.tolls (u : P.Band) {f k g} (sold : Sold P c d f k g) :
    (u.seed c).Tolls (u.seed d) f.mx k.mx g.mx := by
  obtain ⟨peg,rfl,sail⟩ := sold
  filter_upwards [sail] with i hi
  intro h
  specialize hi (u.good i h)
  let k := b.slice (fun i j => (y.rod j).peg (c.atom i)) peg i
  unfold Foot.Sail at hi
  refine ⟨_,_,_,fun j _ _ => (y.rod j).pure _ (k j),hi.single,?_,by rfl,?_,?_⟩
  · intro j
    exact ⟨fun _ => rfl,by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim⟩
  · filter_upwards [b.back i] with j he
    subst i
    simp only [k,UFrame.Branch.slice_base]
    rfl
  · filter_upwards [b.back i] with j he
    subst i
    simp only [UFrame.Branch.slice_base]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
