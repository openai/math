module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Opposite active structure

Opposite through windows (or coefficient systems) carry the opposite active
structure and storage; supports, handles and commutation are unchanged.
The `Active.map` order of application of course reverses.

As with the tensor structure, the opposite of the opposite is definitionally
the original.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {S : Store} {N C : Ac} [Tensor N] {F : AF N C}
variable {X Y Z : N} {U V U' V' : N.op}

namespace AF

/-- Arrow between values, read in the opposite. -/
def opArrow (F : AF N C) (f : Mor (F X) (F Y)) :
    Mor (F.op Y.op) (F.op X.op) :=
  f.op

def unopArrow (F : AF N C) (f : Mor (F.op U) (F.op V)) :
    Mor (F V.unop) (F U.unop) :=
  f.unop

end AF

namespace Active

variable (A : Active F)

/-- Active structure on the opposite category. -/
def op : Active F.op where
  wr f V := F.opArrow (A.wr (F.unopArrow f) V.unop)
  wr_seq f g V := A.wr_seq (F.unopArrow g) (F.unopArrow f) V.unop
  wr_add f g V := A.wr_add (F.unopArrow f) (F.unopArrow g) V.unop
  wr_passive f V := A.wr_passive f.unop V.unop
  wr_natural f g := (A.wr_natural (F.unopArrow f) g.unop).symm
  wr_unit {U U'} f :=
    (IsoA.inv_natural (e := F.iso (tRUnit U'.unop)) (e' := F.iso (tRUnit U.unop))
      (A.wr_unit (F.unopArrow f))).symm
  wr_assoc {U U'} f V W :=
    (IsoA.inv_natural (e := F.iso (tAssoc U'.unop V.unop W.unop))
      (e' := F.iso (tAssoc U.unop V.unop W.unop))
      (A.wr_assoc (F.unopArrow f) V.unop W.unop)).symm

theorem op_wr (f : Mor (F.op U) (F.op U')) (V : N.op) :
    A.op.wr f V = F.opArrow (A.wr (F.unopArrow f) V.unop) := rfl

theorem op_wl (U : N.op) (g : Mor (F.op V) (F.op V')) :
    A.op.wl U g = F.opArrow (A.wl U.unop (F.unopArrow g)) :=
  Mor.seq_assoc (F.map (tBraid U.unop V'.unop).hom)
    (A.wr (F.unopArrow g) U.unop) (F.map (tBraid U.unop V.unop).inv)

theorem op_map (f : Mor (F.op U) (F.op U')) (g : Mor (F.op V) (F.op V')) :
    A.op.map f g =
      F.opArrow (A.wl U'.unop (F.unopArrow g) ≫ₐ A.wr (F.unopArrow f) V.unop) := by
  rw [map, op_wl]; rfl

theorem op_commute (f : Mor (F.op U) (F.op U')) (g : Mor (F.op V) (F.op V')) :
    A.op.Commute f g ↔ A.Commute (F.unopArrow f) (F.unopArrow g) := by
  unfold Commute
  rw [op_wl, op_wl, eq_comm]
  rfl

theorem Commute.op {A : Active F} {f : Mor (F X) (F Y)} {T} {g : Mor (F Z) (F T)}
    (h : A.Commute f g) : A.op.Commute (F.opArrow f) (F.opArrow g) :=
  (A.op_commute ..).mpr h

end Active

namespace Stored

variable {A : Active F} (D : Stored S A)

/-- Opposite storage. -/
def op : Stored S A.op where
  move m _ _ f := F.opArrow (D.move m (F.unopArrow f))
  move_one f := D.move_one (F.unopArrow f)
  move_mul m n _ _ f := D.move_mul m n (F.unopArrow f)
  move_passive m _ _ f := D.move_passive m f.unop
  move_seq m _ _ _ f g := D.move_seq m (F.unopArrow g) (F.unopArrow f)
  move_add m _ _ f g := D.move_add m (F.unopArrow f) (F.unopArrow g)
  move_wr m _ _ f V := D.move_wr m (F.unopArrow f) V.unop
  exists_tiny' f := D.exists_tiny' (F.unopArrow f)
  commute_move hd _ _ _ _ f g := (D.commute_move hd (F.unopArrow f) (F.unopArrow g)).op
  inner' ht _ hm := by
    obtain ⟨u, hus, hu⟩ := D.inner ht hm
    refine ⟨u.symm.op, fun h => hus.inv h, fun {X Y} f => ?_⟩
    rw [A.op_wl, A.op_wl]
    exact (IsoA.inv_natural (e := A.wlIso Y.unop u) (e' := A.wlIso X.unop u)
      (hu (F.unopArrow f))).symm

theorem op_move (m) (f : Mor (F.op U) (F.op V)) :
    D.op.move m f = F.opArrow (D.move m (F.unopArrow f)) := rfl

theorem op_supports (r) (f : Mor (F.op U) (F.op V)) :
    D.op.Supports r f ↔ D.Supports r (F.unopArrow f) := Iff.rfl

theorem IsHandle.op {D : Stored S A} {t} {s : Mor (F X) (F X)} (hs : D.IsHandle t s) :
    D.op.IsHandle t (F.opArrow s) where
  supports := hs.supports
  invol := hs.invol
  release {U V} f := by
    rw [A.op_wl, A.op_wl]
    have h := hs.release (F.unopArrow f)
    rw [← Mor.seq_assoc] at h
    exact h

end Stored
end OAI.NumberTheory.Langlands
