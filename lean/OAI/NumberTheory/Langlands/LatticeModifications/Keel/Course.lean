module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Interlock

/-!
# Flat course

Repeat a machine over an outer countable ultrafilter (course) by
flattening the years.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel.Course

open Supply PIT

variable {I : Type} (J : UFrame ℕ) (s : Station I)

abbrev Year (I : Type) := Σ _ : ℕ, I

@[instance_reducible]
def frame : UFrame (Year I) := J.bind fun _ => s.U

@[instance_reducible]
def station : Station (Year I) where
  U := frame J s
  K i := s.K i.2
  s i := s.s i.2
  F := s.F
  pad := s.pad
  batch := s.batch
  trim := RoleSpare (frame J s)
  starts i := s.starts i.2

@[instance_reducible]
def machine (M : Machine I) : Machine (Year I) where
  bench i := M.bench i.2
  R i := M.R i.2
  Mask i := M.Mask i.2
  finite i := M.finite i.2

variable {M : Machine I} {p : Lamps M}

@[instance_reducible]
def lamps (p : Lamps M) : Lamps (machine M) := fun i => p i.2

@[instance_reducible]
def plate (P : Plate p) : Plate (lamps p) := fun i => P.cut i.2

/-- XP plate family repeated and restricted to the chosen aperture. -/
@[instance_reducible]
def duplex (F : Face) (a : ℚ) (k : ℚ → Bool → Plate p) : Duplex (lamps p) ℚ :=
  along F a fun y c => plate (k y c)

end OAI.NumberTheory.Langlands.LatticeModifications.Keel.Course
