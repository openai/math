module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Lenses: scalar lengths

A lens compares two short slots at a displacement through a good prime
power. If there is a match, the slots are widely separated (since the
width is ≤ 1/10), and this lens accounts for the entire intersection on
specialization. Otherwise we can still take the lens area zero, and don't
require the slots disjoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open MeasureTheory.Langlands

/-- A prime, an exponent, and which end we start from (`low`:
forward in time). The end has nothing to do with the ranking chosen
for the initial slot. -/
@[ext] structure Shot where
  p : Nat.Primes
  j : ℕ
  start : Side

/-- Class-distributed priming displacement. -/
def Sky.disp (K : Sky) (p : Nat.Primes) (j : ℕ) (k : K.G) : K.Z :=
  ((Multiplicative.ofAdd (Real.log p.val), k * K.frob p * k⁻¹) : K.Z) ^ j

/-- Lens area (contact) low to high time. -/
def Sky.contact (K : Sky) (p : Nat.Primes) (j : ℕ) (f g : Profile K.G) : ℝ :=
  Real.log p.val * ∫ z, TimeGroup.scale z * f z *
    (∫ k, g (z * K.disp p j k) ∂haarProb K.G) ∂K.κ

namespace Shot

variable (d : Shot)

def flip : Shot := ⟨d.p, d.j, d.start.flip⟩

@[simp] theorem flip_p : d.flip.p = d.p := rfl
@[simp] theorem flip_j : d.flip.j = d.j := rfl
@[simp] theorem flip_start : d.flip.start = d.start.flip := rfl

@[simp] theorem flip_flip : d.flip.flip = d := by ext <;> simp

def Valid (K : Sky) : Prop := K.good d.p ∧ 0 < d.j

@[simp] theorem valid_flip (K : Sky) : d.flip.Valid K ↔ d.Valid K := Iff.rfl

def contact (K : Sky) (f g : Profile K.G) : ℝ :=
  match d.start with
  | .low => K.contact d.p d.j f g
  | .high => K.contact d.p d.j g f

def area {K : Sky} (X Y : Shape K) : ℝ := d.contact K X.thick Y.thick

@[simp] theorem contact_flip (K : Sky) (f g : Profile K.G) :
    d.flip.contact K f g = d.contact K g f := by
  unfold contact
  rw [flip_start]
  cases d.start <;> rfl

@[simp] theorem area_flip {K : Sky} (X Y : Shape K) : d.flip.area X Y = d.area Y X :=
  d.contact_flip K _ _

end Shot

end OAI.NumberTheory.Langlands.GaloisReciprocity
