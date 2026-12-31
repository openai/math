module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.Evening
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
import OAI.NumberTheory.Langlands.Sounds

/-!
# Twilight through a nonnegative lag

The kindling condition records tagging even by polynomials
vanishing at least twice, for use in bare invoice criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}

namespace LatticeModifications.Sunset

open Polynomial FieldSetup

variable {S : FieldSetup F} {l : S.Scope p}

def Kindles (s : Sunset l) (z : StringTag p) : Prop :=
  ∃ u, s.Tagged z u ∧ X ^ 2 ∣ u

def Kindled (s : Sunset l) (q : l.Quake) : Prop :=
  ∀ j, s.Kindles (q.tag j)

lemma Kindles.order_two {s : Sunset l} {z} (h : s.Kindles z) : X ^ 2 ∣ s.polynomial z := by
  obtain ⟨u,tag,dv⟩ := h
  rw [tag.polynomial_eq]
  exact dv

lemma Kindled.fits {s : Sunset l} {q} (h : s.Kindled q) : s.Fits q := by
  intro j
  obtain ⟨u,hu,-⟩ := h j
  exact ⟨_,hu⟩

lemma twilight_kindles (l : S.Scope p) (floor : ℕ) (i : Option ℤ)
    (h : ∀ j ∈ i, 0 ≤ j) :
    (l.twilight floor).Kindles (Coil.hue p i) := by
  cases i with
  | none => exact ⟨_,l.twilight_none floor,dvd_zero _⟩
  | some i =>
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨_, (Int.toNat_of_nonneg (h i rfl)).symm⟩
    exact ⟨_,l.twilight_hue_poly floor n,pow_dvd_pow _
      (Nat.le_mul_of_pos_right _ (pow_pos p.2.pos _))⟩

end LatticeModifications.Sunset

namespace ArithmeticShtukas.Config

open LatticeModifications FieldSetup Supply

variable (g : Config F) (l : g.setup.Scope p) (floor : ℕ)

lemma tones_kindles (r : g.d.Leg → Option ℤ) (h : ∀ i, ∀ z ∈ r i, 0 ≤ z)
    (a : g.setup.clock.Panel) :
    (l.twilight floor).Kindles (g.tones p r a) := by
  rcases a with i|i
  · exact Sunset.twilight_kindles l floor _ (h i)
  · exact isEmptyElim i

lemma plainLag_kindled {k : g.d.High → ℤ} (hk : 0 ≤ k)
    (x : Col → g.clock.Color) (j : ℕ) :
    (l.twilight floor).Kindled ((g.plainLag l k x).venue.quake j) := by
  intro a
  refine g.tones_kindles l floor (some ∘ (g.d.highFold k).turn) ?_ a
  intro i z h
  obtain rfl : (g.d.highFold k).turn i = z := Option.some.inj h
  rcases i with i|i
  · exact le_rfl
  · exact hk i

theorem fits_plainLag (k : g.d.High → ℤ)
    {f : Face} {x : Col → g.clock.Color}
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (x a)) :
    (g.plainLag l k x).Fits f :=
  plain_fits (g.tags_standard l _ _) hx

end ArithmeticShtukas.Config
end OAI.NumberTheory.Langlands
