module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Clearance.Fairway
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Glide

/-!
# Clearing a comparison via printable rays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Clearance


open PIT Supply Wall Emission Lab Probe

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem law [Forge.DialLaw] : Law := by
  constructor
  intro _ I K _ T D E ι κ σ _ _ _ x U F G m n y z φ r θ h i eff
  obtain ⟨_,_,_,age⟩ := h.clock
  have inc : Hedge.Includes (M := x.machine m) (R := (x.machine n).R)
      (Forge.fence y.bill.edict.toWharf) (Forge.fence z.bill.edict.toWharf) :=
    h.rise.includes age.stocks age.sound h.years _ _
  choose p q qp using h.ray
  have src : Forge.Factory p y.bill.edict θ :=
    ⟨fun a => (qp a).1,fun a => (qp a).2.1⟩
  obtain ⟨_,_,_,av,bv,s⟩ := Forge.Factory.slider (M := x.machine m) (R := (x.machine n).R)
    (B := y.bill) (C := z.bill) (q := q) (θ' := fun a => forward φ (θ a))
    src (fun a => (qp a).2.2.1) h.src h.dst h.setup inc (fun _ _ => h.rise.slots)
    (Years.Painting.skid h.setup z i φ eff) (fun a => (qp a).2.2.2)
    (fun _ _ => rfl) (h.rise.scaled age h.years) (inv_pos.mpr h.rise.pos)
  exact ⟨_,_,_,av,bv,s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Clearance
