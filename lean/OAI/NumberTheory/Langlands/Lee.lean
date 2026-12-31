module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage

/-! # Leeward syntax of the bare dock -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
open PIT DG Bench Supply Thread Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I}
  (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)

abbrev waters : I → Bench := fun i => (x i).bench

abbrev portside : Coast x.waters := fun i => (x i).regionSeed

abbrev Leeward (v : Skiff I Idle) := v.Trim ((x.stage U).hedge m F)

abbrev Windward (c : Seal.Mode) := Rivet ((x.scene U F m).gen c)

theorem portOpen : ((x.stage U).hedge m F).Open := rfl

abbrev Sounding (r : Coast x.waters) := Inlet U x.waters r x.portside

variable {x U F m} {v : Skiff I Idle}

namespace Leeward

abbrev lee (a : x.Leeward U F m v) (c : Seal.Mode) :
    (raft U x.waters x.portside).Rep (x.venue U c F m).C.Obj :=
  a.la (portOpen ..) ((x.scene U F m).gen c)

abbrev littoral (a : x.Leeward U F m v) (c : Seal.Mode) {r} (s : x.Sounding U r) :
    (raft U x.waters r).Rep (x.venue U c F m).C.Obj :=
  (a.lee c).pre s.incl

end Leeward
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

/-! # Age-independent slot and its skiff -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission PIT Supply Lab DG Bench

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I}

structure Course where
  F : Face
  c : Seal.Mode
  z : F → ℂ
  zone : z ∈ (Lab.orthant F).tube
  schedule : ℕ → ℕ

structure Pier (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I) where
  p : Course
  years : Years K S
  U : UFrame I
  m : S.Records

namespace Pier
variable (P : Pier K S)

abbrev venue := P.years.venue P.U P.p.c P.p.F P.m
abbrev C := P.venue.C
abbrev price := P.venue.P.price P.p.z
abbrev Rate := P.C.Obj → ℝ

abbrev Wind := P.years.Windward P.U P.p.F P.m P.p.c
abbrev Live (v) := P.years.Leeward P.U P.p.F P.m v
abbrev wires := thread P.U P.years.waters

variable {P} {v : Skiff I Idle}

abbrev Live.run (a : P.Live v) :
    (Thread.raft P.U P.years.waters P.years.portside).Rep P.C.Obj :=
  a.lee P.p.c

abbrev Live.obj (a : P.Live v) (X : P.wires) := a.run.obj X

abbrev Live.map (a : P.Live v) (X Y : P.wires) (f : Thread.Arr X Y)
    (hf : Thread.Supported P.years.portside f) : a.obj X ⟶ a.obj Y :=
  a.run.map ⟨f, hf⟩

end Pier

abbrev Course.pier (p : Course) (x : Years K S) (U : UFrame I) (m : S.Records) : Pier K S :=
  ⟨p, x, U, m⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
