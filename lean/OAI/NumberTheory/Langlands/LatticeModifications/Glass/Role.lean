module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumRank
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxTip

/-!
# A role on the box stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

abbrev Tint := Badge → ℝ

lemma drum_nonempty (S : FieldSetup F) (I : Type u) : Nonempty (Drum S I) := by
  exact ⟨⟨0, default, fun _ => default, fun _ => default⟩⟩

/-- A word and tape. No certificates on drum; to use a taped role
we usually want `active`. -/
structure Role (U : UFrame I) (r : Station I l y) where
  A : Badges
  valid : r.Valid U A
  d : Drum S I
  t : d.Tape A

namespace Role

variable (X : Role U r)

def active : Prop :=
  X.d.Good r U X.t

def plain {A} (hv : r.Valid U A) : Role U r where
  A := A
  valid := hv
  d := (drum_nonempty S I).some
  t := []

lemma plain_active {A} (hv : r.Valid U A) : (plain hv).active :=
  fun h => (h rfl).elim

abbrev sites := r.poses X.A

def factor (s : Tint) : ℝ := Real.exp (-∑ b ∈ X.A, s b)

def rate : ℝ := r.s0.sigma X.A

lemma factor_pos (s : Tint) : 0 < X.factor s := Real.exp_pos _

lemma rate_pos : 0 < X.rate := r.s0.sigma_pos X.A

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
