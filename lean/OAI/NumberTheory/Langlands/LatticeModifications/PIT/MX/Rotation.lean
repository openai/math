module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! # Rotation by a scalar -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

variable {I : Type} {M : Machine I}

abbrev Coin (M : Machine I) := MX M (Batch.unit M.N) (Batch.unit M.N)

def spin (x : Coin M) (p) : MX M p p :=
  (Rib.right p).inv.seq ((x.wl p).seq (Rib.right p).hom)

variable {U : UFrame I} {x : Coin M} {p q : Batch M.N}

theorem seq_spin (h : x.Uses U (fun _ => ⊥)) (f : MX M p q) :
    (f.seq (spin x q)).Same U ((spin x p).seq f) := by
  obtain ⟨_,_,a⟩ := f.tiny (U := U)
  have g := a.interchange h (.of_forall fun _ => disjoint_bot_right)
  unfold spin
  rw [MX.assoc,MX.assoc,Rib.right_nat,
    ← Rib.inv_hom_seq (.right p) (f.seq _), ← MX.assoc (Rib.right p).hom,
    Rib.right_nat,MX.assoc,Rib.hom_inv_seq,
    ← MX.assoc (f.wr _), ← MX.assoc (x.wl _)]
  exact (Same.refl _).seq (g.seq (.refl _))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
