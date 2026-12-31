module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Chord

/-! # Abstract tariffs

Duties turn scalar fees (potentially on pairs of loci) into lattices.
For a contact depth and a mask, we can charge extra at sites 'fitting'
this pair. -/

@[expose] public section

noncomputable section
open Filter Set Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {R S : Type*}

/-- A bounded fee. -/
def Flat (f : S → ℝ) : Prop := ∃ C, ∀ s, |f s| ≤ C

lemma Flat.const (a : ℝ) : Flat (fun _ : S ↦ a) := ⟨|a|, fun _ ↦ le_rfl⟩

lemma Flat.comp {f : S → ℝ} (hf : Flat f) (r : R → S) : Flat (fun x ↦ f (r x)) := by
  obtain ⟨C,h⟩ := hf
  exact ⟨C, fun x ↦ h _⟩

lemma Flat.add {f g : S → ℝ} (hf : Flat f) (hg : Flat g) : Flat (fun s ↦ f s + g s) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,j⟩ := hg
  exact ⟨_, fun s ↦ (abs_add_le ..).trans (add_le_add (h s) (j s))⟩

lemma Flat.pick {f g a : S → ℝ} (hf : Flat f) (hg : Flat g)
    (h : ∀ s, a s = f s ∨ a s = g s) : Flat a := by
  obtain ⟨C,i⟩ := hf
  obtain ⟨D,j⟩ := hg
  use max C D
  intro s
  rcases h s with e|e <;> rw [e]
  · exact (i s).trans (le_max_left ..)
  · exact (j s).trans (le_max_right ..)

lemma Flat.max {f g : S → ℝ} (hf : Flat f) (hg : Flat g) : Flat (fun s ↦ max (f s) (g s)) :=
  hf.pick hg (fun _ ↦ max_choice ..)

structure Duty (S M Λ : Type*) where
  fits : M → ℝ → Set S
  pay : (S → ℝ) → Λ

namespace Duty

open scoped Classical

variable {M Λ : Type*} (D : Duty S M Λ)

def charge (f : S → ℝ) (c : M) (t r : ℝ) (s : S) : ℝ :=
  f s + if s ∈ D.fits c t then r else 0

lemma flat_charge {f : S → ℝ} (hf : Flat f) (c : M) (t r : ℝ) :
    Flat (D.charge f c t r) :=
  hf.add ((Flat.const r).pick (Flat.const 0) (fun _ ↦ by split <;> simp))

def step (f : S → ℝ) (c : M) (j t : ℝ) : Λ := D.pay (D.charge f c t (j*t))

def zone (f : S → ℝ) (F : ℝ) (Z : Set S) (s : S) : ℝ :=
  if s ∈ Z then f s else F

lemma flat_zone {f : S → ℝ} (hf : Flat f) (F : ℝ) (Z : Set S) : Flat (zone f F Z) :=
  hf.pick (Flat.const F) fun _ ↦ by unfold zone; split <;> simp

def base (f : S → ℝ) (Z : Set S) (F : ℝ) : Λ := D.pay (zone f F Z)

def box (f : S → ℝ) (Z : Set S) (F : ℝ) (c : M) (t : ℝ) : Λ :=
  D.base f (Z ∩ D.fits c t) F

variable [Lattice Λ] [Ranked Λ] [BT Λ]

structure Law : Prop where
  anti {f g : S → ℝ} : Flat f → Flat g → f ≤ g → D.pay g ≤ D.pay f
  add {f : S → ℝ} : Flat f → ∀ b, D.pay (fun s ↦ f s + b) = shift (D.pay f) (-b)
  high {f g : S → ℝ} : Flat f → Flat g → D.pay (fun s ↦ max (f s) (g s)) = D.pay f ⊓ D.pay g

/-- Box chord law on patch of a slot. -/
def Wood {X : Type*} (x : S → X) : Prop :=
  ∀ Z c, ∀ᶠ F in atBot, Chord (D.box (fun _ => 0) (x ⁻¹' Z) F c)

def Tight [Preorder M] : Prop :=
  ∀ ⦃c C : M⦄, c ≤ C → ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → D.fits c v ⊆ D.fits C u

end Duty

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
