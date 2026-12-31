module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Clearing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.GammaGap
public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.Param.TimeTrivial
public import OAI.NumberTheory.Langlands.LocDefs

/-!
# Arch pressure and marked residual after long pulse

After induction the arch cost is one real price per gamma shift,
taken in the tensor pairs. Here is a cut interface after the
long pulse limit and finite cancellations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup _root_.NumberField

def residual (μ : ℂ) := 2 * gap μ - gap 1

def chime (q : Nat.Primes) (j : ℕ) := 2 * Real.log q.val * Real.exp (-delay q j / 2)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

/-- Global shifts. -/
def shifts [HasLoc K] (P : Param (ZF K e)) : Multiset ℂ :=
  ∑ v, (P.locInf v).shifts

/-- Price of global shifts in long pulse limit. Divide by base degree
but not by parameter dimension. -/
def score [HasLoc K] (P : Param (ZF K e)) : ℝ :=
  tally (shifts P) residual / Module.finrank ℚ F

namespace ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}

section
variable {S : OpenSubgroup (AbsGal ℚ)} (d : ProbeData ι S)

/-- Mix normalized block-pair prices at one point. -/
def mix (a : S) (b : d.I → d.J → ℝ) : ℝ :=
  ∑ i, ∑ j, (‖d.x a i‖^2 * ‖d.y a j‖^2) * b i j

end

variable (d : ProbeData ι (fieldMask e)) (P : d.I ⊕ d.J → Param (ZF K e))

/-- Compact mask blocks. -/
def face (i : d.I ⊕ d.J) : Param (galMask K (fieldMask e)) :=
  fieldMask.compact e (P i)

/-- Global blocks fitting the probe. -/
structure Primed [Stabilizers K] [PeriodRings] : Prop extends d.Ready (d.face P) where
  flat (i) : (P i).TimeTrivial

/-- Tensor pair. -/
def duo (i : d.I) (j : d.J) : Param (ZF K e) :=
  P (.inl i) * (P (.inr j)).dual

/-- Normalized tensor-pair price. -/
def price [HasLoc K] (i : d.I) (j : d.J) : ℝ :=
  score (d.duo P i j) / (d.size (.inl i) * (d.size (.inr j) : ℝ))

variable [MeasurableSpace K] [BorelSpace K]

/-- Pressure bounds. -/
structure Pressed (L : ∀ q, Port K q) (b : ℝ) : Prop where
  plain : b ≤ rate d.k d.sharp
  marked {q : Nat.Primes} {t : Target (fieldMask e) q} {z} :
    d.Viable t → d.Shape (d.face P) (L q) t z → ∀ ε : ℝ, 0 < ε →
      b ≤ rate d.k d.sharp + Real.log q.val * faint ε * q.val^t.n +
        chime q t.n * (glint ε * (L q).gain t * d.flash t z)

end ProbeData

variable [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [HasLoc K] [PeriodRings]

/-- Price pressure. -/
class ArchPressure (L : ∀ q, Port K q) : Prop where
  pressed {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
      {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
      {d : ProbeData ι (fieldMask e)} {P : d.I ⊕ d.J → Param (ZF K e)} :
    d.Primed P → ∀ {b}, (∀ a, b ≤ d.mix a (d.price P)) → d.Pressed P L b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
