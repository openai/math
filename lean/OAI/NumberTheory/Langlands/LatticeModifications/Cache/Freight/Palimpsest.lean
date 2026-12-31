module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.LowSale

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Uncuff

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cousin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.FareUses
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.ReleaseOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-! Replica of the payload in a revision, preserving its entry. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable {s : Station I} {R : M.Revision} {p : Batch M.N}

theorem holds_cargo (s : Station I) (p : Batch M.N) : s.Holds (cargo p) :=
  Eventually.of_forall fun _ _ => Housed.zero _

def extract {a : ∀ i, M.N i} (f : Tape M (.pure a) p) (i : I) :
    (M.bench i).Arr (a i) (M.value p i) :=
  (M.bench i).F.map (M.cap i (a i)) ≫ₐ f.fire i

theorem liftCap_extract {a : ∀ i, M.N i} (f : Tape M (.pure a) p) :
    (Tape.liftCap M (extract f)).seq (.release M p) = f := by
  apply Tape.ext
  intro i
  apply M.cap_ext
  change _ ≫ₐ M.fire i ((M.liftCap i (extract f i)).seq (M.release i (p i))) = _
  rw [Machine.fire_seq, ← Mor.seq_assoc, Machine.cap_liftCap, Mor.seq_assoc, Machine.cap_release,
    Mor.seq_aid]
  rfl

def climb {a : ∀ i, M.N i} (f : Tape M (.pure a) p) (v : Grain M.N) :
    Shoot M (v.wr a) (load p v) :=
  Shoot.fromWire M _ _ rfl (fun i => (M.bench i).A.wl _ (extract f i))

theorem climb_dock {a : ∀ i, M.N i} (d : Bool)
    (f : Tape M (.pure a) p) (v : Grain M.N) :
    (climb f v).tape.seq (dock d p v) =
      (uncuff v a).band.seq ((f.wl v.box).seq (orient d p v.box).band) := by
  unfold climb dock ship
  rw [← Tape.assoc, ← uncuff_liftCap v (extract f), Tape.assoc, ← Tape.assoc _ ((Tape.release M p).wl v.box),
    ← Tape.wl_seq, liftCap_extract]

def income (R : M.Revision) (p : Batch M.N) (i : I) :
    (M.bench i).Arr (M.value p i) ((M.revise R).value p i) :=
  extract (M := M.revise R) (reprint R (.release M p)) i

def remount (R : M.Revision) (p : Batch M.N) (v : Grain M.N) :
    Shoot (M.revise R) (load (M := M) p v) (load (M := M.revise R) p v) :=
  Shoot.fromWire _ _ _ rfl (fun i => (M.bench i).A.wl _ (income R p i))

variable (cv : s.TwinCover M R) (x : s.Holds p)
include cv x

local notation "N" => M.revise R

theorem remount_uses (v : Grain M.N) (z : Region M) : (remount R p v).tape.Uses s.U z := by
  have u := (cousin cv (holds_cargo s p) x (Tape.release M p)).uses
    (Tape.clear_release p s.U z)
  apply wire_uses
  filter_upwards [u.fire] with i h
  exact (((M.bench i).s.supports_passive (z i) _).seq h).wl _

variable {v : Grain M.N} (d : Bool) (y : s.Holds v.box)
include y

omit cv y in
theorem holds_joint {q : Batch M.N} (a : s.Holds q) : s.Holds (joint d p q) :=
  match d with
  | false => x.mul a
  | true => a.mul x

theorem remount_dock : Cousin s (dock (M := M) d p v)
    ((remount R p v).tape.seq (dock (M := N) d p v)) := by
  have c := holds_cargo s p
  have h : s.Holds (load p v).box := y
  have u := cousin_band cv h (y.mul c) (uncuff v (M.value p))
  have j := cousin_band cv (y.mul x) (holds_joint x d y) (orient d p v.box)
  have z := (cousin cv c x (Tape.release M p)).wl y
  let g := reprint R (Tape.release M p)
  let goal : Tape (N) _ _ → Prop := Cousin s (dock (M := M) d p v)
  apply (congrArg goal (climb_dock (M := N) d g v)).mpr
  exact u.seq (z.seq j)
omit cv x y in
theorem leg_fac (p s : Batch M.N) (v : Grain M.N) (t : Batch M.N)
    {a : Grain M.N} (f : Shoot M a (load p v)) :
    leg d p s v t f =
      ((((f.tape.seq (dock d p v)).wl s).wr t)).seq (shuffle d p s v.box t).band := by
  rw [leg, swing, cube, Tape.wl_seq, Tape.wr_seq, Tape.assoc]

theorem remount_cube {a b} (z : s.Holds a) (t : s.Holds b) :
    Cousin s (cube (M := M) d p a v b)
      (leg (M := N) d p a v b (remount R p v)) := by
  let goal : Tape (N) _ _ → Prop := Cousin s (cube (M := M) d p a v b)
  apply (congrArg goal (leg_fac (M := N) d p a v b (remount R p v))).mpr
  exact (((remount_dock cv x d y).wl z).wr t).seq
    (cousin_band cv ((z.mul (holds_joint x d y)).mul t)
      (holds_joint x d ((z.mul y).mul t)) (shuffle d p a v.box b))

