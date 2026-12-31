module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.HeldTokens
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryReceipt

/-! Advance a wharf to a revision-year record. Tick and stamp variants with literally fixed content. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf
variable {x : Wharf K I Z}

abbrev Home (x : Wharf K I Z) := Stand.coeff x.yr x.U x.m
abbrev identity (x : Wharf K I Z) : x.To x.Home := .id _

structure Next (x : Wharf K I Z) where
  m : x.S.Records
  r : Recipe x.U (x.yr.lamp m) Z
  A : x.yr.Layouts
  B : x.yr.Layouts
  lx : Qty → Prop
  ly : Qty → Prop
  b : Atoll x.yr x.U m x.F x.G A B r lx ly

namespace Next
variable (n : x.Next)

abbrev y : Wharf K I Z := ⟨_,x.yr,x.U,n.m,n.r,x.F,x.G,n.A,n.B,n.lx,n.ly,n.b⟩

abbrev rev : x.M.Revision := n.y.M.R

abbrev valid (p : x.Parcel) :=
  (leaf (x.yr.resize n.A) x.U x.F n.m).edict.loom.OK p.val

abbrev copy {p} (h : n.valid p) : n.y.Parcel := ⟨p.val,h⟩

structure Match (s : x.Score l) where
  tick (i) : (leaf (x.yr.resize n.B) x.U x.G n.m).edict.loom.OK (s.tick i).val
  ok {v w} : Shoot n.y.M v w → Prop

variable {n} {s : x.Score l}

abbrev Match.score (m : n.Match s) : n.y.Score l where
  stamp := s.stamp.transfer n.rev
  stamp' := s.stamp'.transfer n.rev
  tick i := ⟨_,m.tick i⟩
  ok := m.ok

