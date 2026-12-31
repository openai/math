module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
public import OAI.NumberTheory.Langlands.BiproData.BiproPair
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Product on wires -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

theorem Graded.knot_isIso {N : Ac.{0}} {G : Type} [Tensor N] [AddCommGroup G]
    (R : Graded N G) (x y : Atom N G)
    (h : (R.mul (rfl : x.g + y.g = _)).IsIso) : (R.knot x y).IsIso :=
  (tInterchange ..).hom_isIso.seq ((tLeft _).map_isIso h)

namespace PIT.Machine

variable {I : Type} (M : Machine I) (i : I) (p q : Pkt (M.N i) Grade)

@[instance_reducible]
def data : BiproData (fun j => M.base i (p.term j)) :=
  biproData _

@[instance_reducible]
def pairData : BiproData (fun j : (p.mul q).idx =>
    M.base i (p.term j.1) ⊗ₒ M.base i (q.term j.2)) :=
  (M.data i p).pair (M.data i q)

theorem mult_off (j k) :
    M.mult i p q ≫ₐ M.off i (p.mul q) (j,k) =
      M.off i p j ⊗ₐ M.off i q k ≫ₐ (M.R i).knot (p.term j) (q.term k) := by
  unfold mult off
  exact bipro.lift_proj ..

section
variable {C : Ac} {ι : Type} [Finite ι] {X Y : ι → C}
variable (P : BiproData X) (f : ∀ i, Mor (X i) (Y i))

private theorem lift_eq :
    bipro.lift (fun j => P.proj j ≫ₐ f j) = P.iso.hom ≫ₐ bipro.map f := by
  refine bipro.ext_in fun j => ?_
  rw [bipro.lift_proj, Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, P.iso_hom_proj]

private theorem incl_lift (j) :
    P.incl j ≫ₐ bipro.lift (fun k => P.proj k ≫ₐ f k) =
      f j ≫ₐ bipro.incl Y j := by
  rw [lift_eq, ← Mor.seq_assoc, P.incl_iso_hom, bipro.incl_map]

private theorem lift_iso (h : ∀ j, (f j).IsIso) :
    (bipro.lift (fun j => P.proj j ≫ₐ f j)).IsIso := by
  rw [lift_eq]
  exact P.iso.hom_isIso.seq (bipro.iso (fun j => (h j).iso)).hom_isIso

end

theorem into_mult (j k) :
    M.into i p j ⊗ₐ M.into i q k ≫ₐ M.mult i p q =
      (M.R i).knot (p.term j) (q.term k) ≫ₐ M.into i (p.mul q) (j,k) :=
  incl_lift (Y := fun l => M.base i ((p.mul q).term l)) (M.pairData i p q)
    (fun _ => (M.R i).knot _ _) (j,k)

theorem mult_isIso_of_knot
    (h : ∀ j k, ((M.R i).knot (p.term j) (q.term k)).IsIso) :
    (M.mult i p q).IsIso :=
  lift_iso (Y := fun l => M.base i ((p.mul q).term l)) (M.pairData i p q)
    (fun _ => (M.R i).knot _ _) (fun _ => h ..)

theorem eq_out_pair {Z} {f g : Mor (M.wire i p ⊗ₒ M.wire i q) Z}
    (h : ∀ j k, M.into i p j ⊗ₐ M.into i q k ≫ₐ f =
      M.into i p j ⊗ₐ M.into i q k ≫ₐ g) : f = g :=
  (M.pairData i p q).ext_out fun _ => h ..

end PIT.Machine
end OAI.NumberTheory.Langlands.LatticeModifications
