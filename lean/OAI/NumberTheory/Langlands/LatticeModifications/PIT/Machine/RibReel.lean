module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.PktPerm
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-! # Passive realization of packet permutation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Machine

variable (M) (i : I)

/-- Reindex within base. -/
def spindle (x y : Atom (M.N i) Grade) (h : x.g = y.g) (d : IsoA x.aux y.aux) :
    IsoA (M.base i x) (M.base i y) :=
  d.tensor ((congrArg (M.R i).v h).rec (.refl _))

variable {p q : Pkt (M.N i) Grade}

def reel (d : PktPerm p q) : IsoA (M.wire i p) (M.wire i q) :=
  (bipro.iso fun j => M.spindle i _ _ (d.degree j) (d.iso j)).trans
    (bipro.reindex (fun k => M.base i (q.term k)) d.reindex)

theorem into_reel (d : PktPerm p q) (j) :
    M.into i p j ≫ₐ (M.reel i d).hom =
      (M.spindle i _ _ (d.degree j) (d.iso j)).hom ≫ₐ M.into i q _ := by
  simp [reel, into, wire]
  rw [bipro.incl_reindex_hom (fun k => M.base i (q.term k)) d.reindex]

theorem eval_spindle (x y : Atom (M.N i) Grade) (h : x.g = y.g) (d : IsoA x.aux y.aux) :
    (Ent.ofEq (M.R i) (M.bench i).A h ((M.bench i).F.map d.hom)).eval =
      (M.bench i).F.map (M.spindle i x y h d).hom := by
  rcases x with ⟨g, _⟩
  rcases y with ⟨k, _⟩
  change g = k at h
  subst k
  rw [Ent.eval, Ent.ofEq, Car.act_regrade, Car.act_pure, Active.wr_passive]
  rfl

theorem fire_eq_reel (d : PktPerm p q) :
    M.fire i (d.hom _ _) = (M.bench i).F.map (M.reel i d).hom := by
  apply ((M.bench i).F.mapBipro (M.wireBipro i p)).ext_out
  intro j
  change (M.bench i).F.map (M.into i p j) ≫ₐ _ = (M.bench i).F.map (M.into i p j) ≫ₐ _
  rw [PktPerm.hom, into_fire_rows, ← AF.map_seq, into_reel, AF.map_seq, PktPerm.forth,
    eval_spindle]

end Machine

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
