module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Shapes of slots

P8 §§70,72. We work at one split compact level throughout any finite
calculation. Locations `TimeGroup G` with Haar κ. Rather than the class of
"regular" profiles of §70.1, our regularity hypothesis for fees / activation
is just Jordan and finite energy. We use actual Borel profiles, with
relations modulo null sets.
-/

@[expose] public section

noncomputable section

open TopologicalSpace MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- Compact-level background for pressure: a compact group, good primes
and their chosen motions, and energy of profiles. -/
structure Sky where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [meas : MeasurableSpace G]
  [isTop : IsTopologicalGroup G]
  [borel : BorelSpace G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [second : SecondCountableTopology G]
  good : Nat.Primes → Prop
  frob : Nat.Primes → G
  energy : Profile G → ℝ≥0∞

namespace Sky
attribute [instance] group top meas isTop borel compact t2 second

abbrev Z (K : Sky) := TimeGroup K.G
abbrev κ (K : Sky) := TimeGroup.kappa K.G

def Regular (K : Sky) (f : Profile K.G) : Prop :=
  f.Jordan ∧ K.energy f ≠ ⊤
end Sky

/-- Low: rank by μ, negative activation, own board fee `y`.
High: rank by ν, positive activation, own board fee `x`. -/
inductive Side where
  | low
  | high
  deriving DecidableEq

namespace Side

def flip : Side → Side
  | low => high
  | high => low

@[simp] theorem flip_low : low.flip = high := rfl
@[simp] theorem flip_high : high.flip = low := rfl
@[simp] theorem flip_flip (s : Side) : s.flip.flip = s := by cases s <;> rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- μ or ν. -/
def mass : Side → Profile G → ℝ
  | low => Profile.mass
  | high => Profile.moment

@[simp] theorem mass_low (f : Profile G) : low.mass f = f.mass := rfl
@[simp] theorem mass_high (f : Profile G) : high.mass f = f.moment := rfl

theorem mass_nonneg (s : Side) (f : Profile G) : 0 ≤ s.mass f := by
  cases s
  · exact integral_nonneg f.nonneg
  · exact integral_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (f.nonneg z))

end Side

@[ext] structure Shape (K : Sky) where
  side : Side
  thick : Profile K.G

namespace Shape

variable {K : Sky} (X : Shape K)

def mass : ℝ := X.side.mass X.thick
def otherMass : ℝ := X.side.flip.mass X.thick
def energy : ℝ := (K.energy X.thick).toReal
abbrev Regular : Prop := K.Regular X.thick

theorem mass_nonneg : 0 ≤ X.mass := Side.mass_nonneg ..
theorem otherMass_nonneg : 0 ≤ X.otherMass := Side.mass_nonneg ..
theorem energy_nonneg : 0 ≤ X.energy := ENNReal.toReal_nonneg

/-- In time band [`a`, `b`] up to null sets. -/
def InBand (a b : ℝ) : Prop :=
  ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → z.1.toAdd ∈ Set.Icc a b

/-- Short slots for lens calculations. -/
def Short : Prop := ∃ a, X.InBand a (a + 1 / 10)

/-- A subslot obtained by cutting thickness. -/
def Starts (Y : Shape K) : Prop :=
  ∀ᵐ z ∂K.κ, X.thick z ≤ Y.thick z

/-- A location mask. Sides need not agree: thus one can also pass between
the two rankings. -/
def Mask (Y : Shape K) : Prop :=
  ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → X.thick z = Y.thick z

def Apart (Y : Shape K) : Prop :=
  ∀ᵐ z ∂K.κ, X.thick z = 0 ∨ Y.thick z = 0

/-- Partition by location, same ranking on all pieces. -/
structure Partition {ι : Type*} [Fintype ι] (Y : ι → Shape K) : Prop where
  side (i) : (Y i).side = X.side
  mask (i) : (Y i).Mask X
  ae : ∀ᵐ z ∂K.κ, X.thick z = ∑ i, (Y i).thick z

theorem Mask.refl : X.Mask X := Filter.Eventually.of_forall fun _ _ => rfl

variable {X Y W : Shape K}

theorem Starts.refl (X : Shape K) : X.Starts X := Filter.Eventually.of_forall fun _ => le_rfl

theorem Starts.trans (h₁ : W.Starts Y) (h₂ : Y.Starts X) : W.Starts X :=
  (h₁.and h₂).mono fun _ ⟨h₁, h₂⟩ => le_trans h₁ h₂

theorem Mask.starts (h : Y.Mask X) : Y.Starts X := by
  apply h.mono
  intro z hz
  by_cases hy : Y.thick z = 0
  · exact hy.le.trans (X.thick.nonneg_apply z)
  · exact (hz hy).le

theorem Mask.trans (h₁ : W.Mask Y) (h₂ : Y.Mask X) : W.Mask X :=
  (h₁.and h₂).mono fun _ ⟨h₁, h₂⟩ hw => (h₁ hw).trans (h₂ ((h₁ hw) ▸ hw))

theorem InBand.mask {a b : ℝ} (h : X.InBand a b) (m : Y.Mask X) :
    Y.InBand a b :=
  (h.and m).mono fun _ ⟨h, m⟩ hy => h ((m hy) ▸ hy)

theorem Short.mask (h : X.Short) (m : Y.Mask X) : Y.Short := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, ha.mask m⟩

theorem Apart.symm (h : X.Apart Y) : Y.Apart X :=
  h.mono fun _ hz => hz.symm

end Shape

end OAI.NumberTheory.Langlands.GaloisReciprocity
