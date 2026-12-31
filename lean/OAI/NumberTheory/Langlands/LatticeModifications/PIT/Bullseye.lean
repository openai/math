module

public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Telescope

/-!
# Two sent editions on a common floor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type}

/-- Fixed wharf, grove and heading for printing related editions. -/
structure Bullseye (M : Machine I) (D ι : Type) extends Wharf M where
  grove : Grove M
  head : Heading D ι

namespace Bullseye

variable {M : Machine I} {D ι : Type}

/-- Data which may vary across copies. The reader in `bill` uses that very office;
`Print` requires the office also give a dispatch. -/
structure Copy (_ : Bullseye M D ι) where
  office : Office M D
  orders : Orders M D
  stamp : Stamp M

variable {x : Bullseye M D ι} [Serre.Available.{0}]

abbrev Copy.bill (m : x.Copy) : Playbill M D ι where
  edict := ⟨x.toWharf, m.orders, x.head⟩
  reader := m.office.reader x.st.U
  grove := x.grove
  stamp := m.stamp

abbrev Expands (m n : x.Copy) (r : ℝ) : Prop :=
  Office.Telescopes m.office n.office x.st x.head r

variable [AddCommGroup D]

structure Print (m : x.Copy) (L : Lab ι) (b : ℕ) : Prop extends m.bill.Production L b where
  sent : m.bill.Sent m.office
  exterior : m.bill.Exterior
  guardAny : x.grove.hedge.guard = .any M

end Bullseye

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
