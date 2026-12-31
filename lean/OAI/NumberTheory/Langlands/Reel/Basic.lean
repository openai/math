module

public import OAI.NumberTheory.Langlands.MotionArtin
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Markings in a fixed compact group

The width parameter for a reel is `k : ℕ` (precision in words). A fixed
compact Lie stage carries the compact representations; additionally, each
width has a finite Galois marking. The fields `mask` and `hue` are fixed
and play different roles; splitting always means with respect to the mask.
The hue will be an imaginary quadratic.

Reels don't have to be increasing. Good set fixed, Frobenius displacements
lifted *once* to the compact group.

See P9 sw:P1–P3, sr:s03; also used for P8.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open LieQuotient

/-- Sequence of stages used in the arithmetic packet construction. -/
structure Reel (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] where
  base : LieQuotient K
  mask : GField
  hue : GField
  mask_le : artin K mask ≤ base
  hue_le : artin K hue ≤ base
  F : ℕ → GField
  mask_le_F (k) : mask ≤ F k
  hue_le_F (k) : hue ≤ F k
  good : Set Nat.Primes
  lift : Nat.Primes → K

namespace Reel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (k : ℕ)

/-- Width stage. -/
def q : LieQuotient K := C.base ⊔ artin K (C.F k)

/-- Compact label group at width k. -/
abbrev G : Type := (C.q k).G

/-- Finite label group. -/
abbrev A : Type := (C.F k).G

lemma base_le : C.base ≤ C.q k := le_sup_left

lemma artin_le : artin K (C.F k) ≤ C.q k := le_sup_right

/-- Projection to the fixed stage. -/
def tr : C.G k →ₜ* C.base.G := projOfLE (C.base_le k)

/-- Projection to finite marking. -/
def label : C.G k →ₜ* C.A k := toArtin (C.artin_le k)

/-- Mask projection on base. -/
def paint : C.base.G →ₜ* C.mask.G := toArtin C.mask_le

/-- Mask projection on finite group. -/
def dye : C.A k →* C.mask.G := GField.res (C.mask_le_F k)

/-- Hue projection on base. -/
def shade : C.base.G →ₜ* C.hue.G := toArtin C.hue_le

/-- Hue projection on finite group. -/
def pigment : C.A k →* C.hue.G := GField.res (C.hue_le_F k)

/-- Displacement at base stage. -/
def phiBase (p : Nat.Primes) : C.base.G := C.base.proj (C.lift p)

/-- Displacement at width stage. -/
def phi (p : Nat.Primes) : C.G k := (C.q k).proj (C.lift p)

/-- Good split primes. -/
def split : Set Nat.Primes := {p | p ∈ C.good ∧ C.paint (C.phiBase p) = 1}

lemma mem_split (p : Nat.Primes) :
    p ∈ C.split ↔ p ∈ C.good ∧ C.paint (C.phiBase p) = 1 := Iff.rfl

lemma tr_surjective : Function.Surjective (C.tr k) := projOfLE_surjective _
lemma label_surjective : Function.Surjective (C.label k) := toArtin_surjective _
lemma paint_surjective : Function.Surjective C.paint := toArtin_surjective _
lemma dye_surjective : Function.Surjective (C.dye k) := GField.surjective_res _
lemma shade_surjective : Function.Surjective C.shade := toArtin_surjective _
lemma pigment_surjective : Function.Surjective (C.pigment k) := GField.surjective_res _

lemma tr_proj (x : K) : C.tr k ((C.q k).proj x) = C.base.proj x := projOfLE_proj ..

lemma label_proj (x : K) :
    C.label k ((C.q k).proj x) = GalCompact.artin K _ x := toArtin_proj ..

lemma paint_proj (x : K) :
    C.paint (C.base.proj x) = GalCompact.artin K _ x := toArtin_proj ..

lemma shade_proj (x : K) :
    C.shade (C.base.proj x) = GalCompact.artin K _ x := toArtin_proj ..

@[simp] lemma dye_label (x : C.G k) :
    C.dye k (C.label k x) = C.paint (C.tr k x) := by
  simp [dye, label, tr, paint]

@[simp] lemma pigment_label (x : C.G k) :
    C.pigment k (C.label k x) = C.shade (C.tr k x) := by
  simp [pigment, label, tr, shade]

@[simp] lemma tr_phi (p : Nat.Primes) :
    C.tr k (C.phi k p) = C.phiBase p := tr_proj ..

end Reel
end OAI.NumberTheory.Langlands
