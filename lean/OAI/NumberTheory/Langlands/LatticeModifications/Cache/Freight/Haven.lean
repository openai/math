module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Nudge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Dose
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-! Station with trolley and Atoll for the matching widths and recipe. Axis arrows on a loaded flag. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


open DG _root_.CategoryTheory

structure Haven (K : Ac.{0}) [Tensor K] (I Z : Type) where
  S : Theme I
  yr : Years K S
  U : UFrame I
  F : Face
  G : Face
  m : S.Records
  h : Perch yr U F G m
  t : Trolley h Z
  b : Atoll yr U m F G h.A h.B t.recipe t.lx t.ly

namespace Haven
variable (x : Haven K I Z)

abbrev L : Wharf K I Z := ⟨x.S,x.yr,x.U,x.m,_,x.F,x.G,_,_,_,_,x.b⟩
abbrev R : Wharf K I Z := ⟨x.S,x.yr,x.U,x.m,_,x.G,x.F,_,_,_,_,x.b.symm⟩
abbrev node (v : x.h.net.Obj) : x.L.Grain := v.val

theorem grow (v : x.h.net.Obj) : x.R.Grow (x.node v) := v.property

abbrev Hot (v : x.h.net.Obj) (p : x.L.Parcel) := x.t.HotX (x.h.node v) p
theorem on {v p} (h : x.Hot v p) : x.L.On (x.node v) p := ⟨v.property,h⟩

abbrev pointS (u : x.L.Fife l H) (w : x.L.Grain) (v : x.h.net.Obj) (p : x.L.Parcel) :=
  x.b.post u false (x.node v) p w

abbrev pointT (u : x.R.Fife l H) (w : x.R.Grain) (q : x.R.Parcel) (v : x.h.net.Obj) :=
  x.R.b.post u true w q (x.node v)


variable {v w : x.h.net.Obj} {p q : x.L.Parcel}

abbrev branch (e : x.h.net.edge v w) (p) := Wharf.bend (x := x.L) e.shoot p

abbrev mx (f : x.h.Step p q) : x.L.Tester p q :=
  f.f.tape (x.yr.viewer x.m).mask

abbrev curve (v) (f : x.h.Step p q) := Wharf.arch (x := x.L) (x.node v) (x.mx f)

abbrev start (e : x.h.net.edge v w) (p) (a : x.L.Grain) :=
  toll (Wharf.belt (x.branch e p)) a

abbrev turn (v) (f : x.h.Step p q) (a : x.L.Grain) :=
  toll (Wharf.belt (x.curve v f)) a

abbrev lap (e : x.h.net.edge v w) (a : x.R.Grain) (r : x.R.Parcel) :=
  haul (x.R.b.box a r) e.shoot

theorem branch_spin (e : x.h.net.edge v w) (p) : x.L.Spins (x.branch e p) :=
  Wharf.spins_bend p e.legal

theorem curve_spin (v) (f : x.h.Step p q) : x.L.Spins (x.curve v f) :=
  Wharf.spins_arch _ (Tape.uses_cut (x.h.billX.edict.loom.uses f.go) _)

theorem can_run (e : x.h.net.edge v w) : x.R.Runs e.shoot :=
  Wharf.runs e.legal


theorem start_spur (e : x.h.net.edge v w) (p) :
    x.t.spur p e = x.start e p x.t.sat := by
  unfold Trolley.spur Perch.drive
  dsimp only
  rw [MX.wl_id,MX.seq_id]
  rfl

theorem turn_heel (v) (f : x.h.Step p q) :
    x.t.heel v f = x.turn v f x.t.sat := by
  unfold Trolley.heel Perch.pedal
  dsimp only
  rw [show (Shoot.id _ _).mx = MX.id _ (v.val.box) from
    congrArg Tape.mx (Shoot.tape_id _),MX.wl_id,MX.wr_id,MX.id_seq]
  rfl

abbrev stop (p : x.L.Parcel) : x.h.Step p p := ⟨_, .id _⟩

theorem still (v p a) : x.turn v (x.stop p) a = .id _ _ := by
  change toll ((Tape.id _ _).wl _) _ = _
  rw [Tape.wl_id, toll_id]

theorem pause {e : x.h.net.edge v v} (h : e.shoot = Shoot.id _ _) (p a) :
    x.start e p a = .id _ _ := by
  change toll ((e.shoot.tape.wl _).wr _) _ = _
  rw [h, Shoot.tape_id, Tape.wl_id, Tape.wr_id, toll_id]

theorem wait {e : x.h.net.edge v v} (h : e.shoot = Shoot.id _ _) (a q) :
    x.lap e a q = .id _ _ := by
  rw [lap,h]; exact haul_id ..

