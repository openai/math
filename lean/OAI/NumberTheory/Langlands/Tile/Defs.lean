module

public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Prefix and suffix on coefficient words

For Paper 7, in particular the unified Jordan argument.
One scalar register has value in a finite ring `R`, with prefix
in `P` and suffix in `S`. The prefix is a quotient map. The
suffix is computed by subtracting the chosen *tile* (section)
from the full value. No freeness or DVR hypothesis is needed
at this level. In particular one can take:

* one local ring of precision m+n with prefix precision m;
* two local rings (same or different residue characteristic), one
  occupying the whole prefix and the other the whole suffix.

Geometrically the prefix is a common-boundary reading, while the
suffix represents a potential loss of precision at high rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Prefix quotient with section, and suffix-ring model of the kernel. -/
structure Tile (R P S : Type) [CommRing R] [CommRing P] [CommRing S] where
  /-- Prefix quotient. -/
  top : R →+* P
  /-- Ring action on suffixes. (Not the suffix itself.) -/
  tail : R →+* S
  /-- Inclusion of a pure suffix. -/
  inj : S →+ R
  /-- Chosen lift of each prefix (not additive). -/
  sec : P → R
  top_sec (x) : top (sec x) = x
  sec_zero : sec 0 = 0
  injective : Function.Injective inj
  top_eq_zero_iff (x) : top x = 0 ↔ ∃ y, inj y = x
  inj_tail_mul (x y) : inj (tail x * y) = x * inj y

namespace Tile

attribute [simp] sec_zero top_sec

variable {R P S : Type} [CommRing R] [CommRing P] [CommRing S] (T : Tile R P S)

lemma surjective : Function.Surjective T.top :=
  fun x => ⟨_, T.top_sec x⟩

@[simp]
lemma top_inj (y) : T.top (T.inj y) = 0 :=
  (T.top_eq_zero_iff _).2 ⟨_, rfl⟩

lemma exists_suf (x : R) : ∃ y, T.inj y = x - T.sec (T.top x) := by
  rw [← T.top_eq_zero_iff]
  simp

/-- Suffix, computed relative to the chosen prefix lift. -/
def suf (x : R) : S := (T.exists_suf x).choose

lemma inj_suf (x : R) : T.inj (T.suf x) = x - T.sec (T.top x) :=
  (T.exists_suf x).choose_spec

@[simp]
lemma sec_add_inj_suf (x : R) : T.sec (T.top x) + T.inj (T.suf x) = x := by
  rw [T.inj_suf, add_sub_cancel]

@[simp]
lemma suf_sec (x : P) : T.suf (T.sec x) = 0 := by
  apply T.injective
  simp [T.inj_suf]

@[simp]
lemma suf_zero : T.suf 0 = 0 := by
  simpa using T.suf_sec 0

@[simp]
lemma suf_add_inj (x : R) (y : S) : T.suf (x + T.inj y) = T.suf x + y := by
  apply T.injective
  simp [T.inj_suf, add_sub_right_comm]

@[simp]
lemma suf_inj (y : S) : T.suf (T.inj y) = y := by
  simpa using T.suf_add_inj 0 y

/-- Bijection of letters with prefix/suffix pairs. -/
def equiv : R ≃ P × S where
  toFun x := (T.top x, T.suf x)
  invFun y := T.sec y.1 + T.inj y.2
  left_inv x := T.sec_add_inj_suf x
  right_inv y := by simp

end Tile
end OAI.NumberTheory.Langlands
