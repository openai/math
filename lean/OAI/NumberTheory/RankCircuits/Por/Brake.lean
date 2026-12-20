/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj} {P : Board G}

namespace Body
variable {b : Body P X} {k : P.K}

def pace (b : Body P X) (k : P.K) := sts (b.speed k)
def fuel (b : Body P X) (k : P.K) := b.mass * b.pace k

def Finite (b : Body P X) (k : P.K) := b.speed k ≼ 1

lemma Finite.st (h : b.Finite k) : HasSt (b.speed k) (b.pace k) := has_sts h

lemma Finite.st_energy (h : b.Finite k) : HasSt (b.energy k) (b.fuel k) :=
  b.energy_st h.st

lemma Finite.nn (h : b.Finite k) : 0 ≤ b.pace k :=
  (HasSt.zero.le h.st).mpr (.of_le (b.speed_nn _))

lemma finite_of_energy (l : b.energy k ≼ 1) : b.Finite k := by
  rw [energy_eq] at l; unfold Finite; trop [b.size]

end Body

variable {a : Body P X} {b : Body P Y} {c : Body P Z} {f : X ⟶ₕ Y} {k : P.K}

lemma Bridge.finite (p : Bridge a b f) (h : a.Finite k) : b.Finite k := by
  apply Body.finite_of_energy; trop [p.energy k,h.st_energy,b.energy_nn k]

lemma Bridge.fuel (p : Bridge a b f) (h : a.Finite k) :
    b.fuel k ≤ a.fuel k :=
  ((p.finite h).st_energy.le h.st_energy).mpr (by trop [p.energy k])


lemma Split.fuel (s : Split a b c f) (h : a.Finite k) :
    b.fuel k + c.fuel k ≤ a.fuel k := by
  obtain ⟨_,t⟩ := s.tail
  apply (((s.head.finite h).st_energy.add (t.finite h).st_energy).le h.st_energy).mpr
  trop [s.super k]
