module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Turret
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

/-!
# Legacy coordinates

Use the same wheel machine for both slots. Pull the machine up the
second-coordinate projection from the product year, reading one specified
old mask, and allowing all new masks. Here are the syntax operations before
authorization. `Legacy.Link` challenges the new orders to honor these
old actions; it suffices to test on shots/aparts and convoy motions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Filter Cube

variable {I : Type} {B : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']

namespace Turret

variable (R : Turret)

@[instance_reducible]
def machine (B : Machine I) : Machine (R.Year I) where
  bench y := B.bench y.2
  R y := B.R y.2
  Mask y := R.M y.1

@[instance_reducible]
def parcel (B : Machine I) (p : Batch B.N) : Batch (R.machine B).N :=
  fun y => p y.2

/-- Reindex matrices linearly. -/
def act (k : ∀ i, B.Mask i) {p q} :
    MX B p q →ₗ[ℚ] MX (R.machine B) (R.parcel B p) (R.parcel B q) where
  toFun f := fun y _ => f.val y.2 (k y.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Turret

/-- Mask and yaw choice for lifting. -/
structure Legacy (R : Turret) (B : Machine I)
    (D D' : Type) [AddCommGroup D] [AddCommGroup D'] where
  mask (i : I) : B.Mask i
  yaw : D →+ D'

namespace Legacy

variable {R : Turret} {n : ℕ} (l : Legacy R B D D')

abbrev act {p q} := R.act l.mask (p:=p) (q:=q)


def entry : Entry I D →+ Entry (R.Year I) D' where
  toFun x := ⟨x.width, x.year ∘ Prod.snd, l.yaw x.yaw⟩
  map_zero' := Entry.ext rfl rfl (map_zero _)
  map_add' _ _ := Entry.ext rfl rfl (map_add _ _ _)

@[instance_reducible]
def sheet (p : Sheet B.N D) : Sheet (R.machine B).N D' :=
  ⟨R.parcel B p.box, l.entry p.tag⟩

theorem sheet_one : l.sheet 1 = 1 :=
  Sheet.ext rfl (map_zero l.entry)

theorem sheet_mul (p q) : l.sheet (p*q) = l.sheet p * l.sheet q :=
  Sheet.ext rfl (map_add l.entry p.tag q.tag)

@[instance_reducible]
def board (x : Board B D n) : Board (R.machine B) D' n where
  obj s := l.sheet (x.obj s)
  map h := l.act (x.map h)

@[instance_reducible]
def upHop {y : R.Year I} (h : Hop B y.2 n) : Hop (R.machine B) y n where
  ped := h.ped
  gain := h.gain
  act _ := h.act (l.mask y.2)

@[instance_reducible]
def convoy (c : Convoy B D n) : Convoy (R.machine B) D' n where
  base := l.sheet c.base
  fee := l.entry c.fee
  hop y a := l.upHop (c.hop y.2 a)

/-- Honoring-order condition can work with this particular motion family. -/
@[instance_reducible]
def outerMotion (z : R.T → Motion B n) : Motion (R.machine B) n :=
  fun y => l.upHop (z y.1 y.2)

variable {ι ι' : Type} (e : Edict B D ι) (E : Edict (R.machine B) D' ι')

/-- Legacy order test. The movement clause explicitly mentions a convoy:
the upper Station has the right to choose its column differently at
different outer indices. -/
structure Link : Prop where
  frame : E.st.U = R.frame e.st.U
  obj {p} : e.program.ok p → E.program.ok (l.sheet p)
  legal {p q f} : e.loom.Legal (p:=p) (q:=q) f → E.loom.Legal (l.act f)
  relief {d} : e.head.eff d → E.head.eff (l.yaw d)
  shot {b p f} : e.program.ok p → e.fired b p f → E.fired b (l.sheet p) (l.act f)
  apart {n : ℕ} {d : Fin n → D} : e.apart d → E.apart (l.yaw ∘ d)
  motion {n : ℕ} (c : Convoy B D n) :
    e.loom.Candidate c → ∀ m, (l.convoy c).Selects E.st.U m → E.motion (l.entry c.fee) m

end Legacy

namespace Legacy

variable {R : Turret} {l : Legacy R B D D'} {ι ι' : Type}
  {e : Edict B D ι} {E : Edict (R.machine B) D' ι'}

@[instance_reducible]
def Link.packet (h : l.Link e E) (p : e.Packet) : E.Packet := ⟨l.sheet p.val,h.obj p.ok⟩

end Legacy

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
