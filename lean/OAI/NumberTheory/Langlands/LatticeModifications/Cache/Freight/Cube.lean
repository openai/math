module

public import OAI.NumberTheory.Langlands.LatticeModifications.RibOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.ReleaseTape
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShootTape

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p q v w : Batch M.N} (d : Bool)

/-- Product of static and dynamic packet. Dynamic first if `d`. -/
def joint (d : Bool) (p v : Batch M.N) : Batch M.N :=
  match d with
  | false => p.mul v
  | true => v.mul p

def static (d : Bool) (f : Tape M p q) (v) : Tape M (joint d p v) (joint d q v) :=
  match d with
  | false => f.wr v
  | true => f.wl v

def dyn (d : Bool) (p) (f : Tape M v w) : Tape M (joint d p v) (joint d p w) :=
  match d with
  | false => f.wl p
  | true => f.wr p

def orient (d : Bool) (p v : Batch M.N) : Rib (v.mul p) (joint d p v) :=
  match d with
  | false => Rib.braid _ _
  | true => Rib.refl _

/-- Stamp, seed and tester product. -/
abbrev stack (s v x : Batch M.N) : Batch M.N := (s.mul v).mul x

def shiftR (p s v x : Batch M.N) :
    Rib (stack s (v.mul p) x) ((stack s v x).mul p) :=
  ((Rib.assoc s v p).symm.wr x).trans <|
    (Rib.assoc _ _ _).trans <|
      ((Rib.braid _ _).wl _).trans (Rib.assoc _ _ _).symm

/-- Pull static piece out through stamp and tester. -/
def shuffle (p s v x : Batch M.N) :
    Rib (stack s (joint d p v) x) (joint d p (stack s v x)) :=
  (((orient d p v).symm.wl s).wr x).trans <|
    (shiftR _ _ _ _).trans (orient d p _)

/-- Value reinserted as grade zero. -/
abbrev cargo (p : Batch M.N) := Batch.pure (M.value p)

def ship (p v : Batch M.N) :
    Tape M (v.mul (cargo p)) (joint d p v) :=
  ((Tape.release M p).wl v).seq (orient d p _).band

/-- Context version of cube. -/
def banner (p s v x : Batch M.N) :
    Tape M (stack s (v.mul (cargo p)) x) (joint d p (stack s v x)) :=
  (((ship d p v).wl s).wr x).seq (shuffle d p s _ x).band

def uncuff (v : Grain M.N) (a) :
    Rib (v.wr a).box (v.box.mul (.pure a)) :=
  fun _ => {
    reindex := (Equiv.prodPUnit _).symm
    degree := fun _ => (add_zero _).symm
    iso := fun _ => .refl _
  }

/-- Add static packet value as payload on a seed. -/
abbrev load (p : Batch M.N) (v : Grain M.N) := v.wr (M.value p)

def dock (p : Batch M.N) (v : Grain M.N) :
    Tape M (load p v).box (joint d p v.box) :=
  (uncuff v (M.value p)).band.seq (ship d p _)

def cube (p s : Batch M.N) (v : Grain M.N) (x) :
    Tape M (stack s (load p v).box x) (joint d p (stack s v.box x)) :=
  (((dock d p v).wl s).wr x).seq (shuffle d p s _ x).band

def toll (f : Tape M p q) (v) : Shoot M (load p v) (load q v) :=
  Shoot.fromWire M _ _ rfl fun i => (M.bench i).A.wl _ (f.fire i)

/-- Def. eq. `Shoot.spectate`. -/
def haul (p) {u v} (f : Shoot M u v) : Shoot M (load p u) (load p v) :=
  fun i => (f.val i).whiskR _

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
