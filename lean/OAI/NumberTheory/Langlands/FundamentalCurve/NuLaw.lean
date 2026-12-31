module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuBasic
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
public import OAI.NumberTheory.Langlands.ArchBounds

/-!
# Reading Euler data from place measures
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

namespace Nu

open Extensions

/-- Recover a nonzero multiset (zero not a member) by positive power sums. -/
def fromPowers (p : ℕ+ → ℂ) : Multiset ℂ :=
  Classical.epsilon fun A => 0 ∉ A ∧ ∀ m : ℕ+, A.powerSum (m : ℕ) = p m

/-- Radial data of a multiset of shifts, in the symmetric normalization.
Both endpoints positive; we only require Ioc measurements. -/
def radial (A : Multiset ℂ) (a b : Ioi (0:ℝ)) : ℂ :=
  ∫ x in Ioc a.val b.val,
    (A.map (fun μ => archKernel (1/2+μ) x)).sum

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {F : Type} [Field F] [NumberField F]
  (μ : Place F → Measure (TimeGroup G))
  (E : Param (TimeGroup G))

/-- Local conductor exponent read from the time-zero part of the place measure. -/
def readArtin (v : FinPlace F) : ℝ :=
  -(∫ z in {z | z.1 = 1}, E.char z⁻¹ - E.dim ∂(lambda (μ v))).re / v.logNorm

def readRoots (v : FinPlace F) : Multiset ℂ :=
  fromPowers fun m =>
    (∫ z in {z | z.1.toAdd = primeTimeK (v,m)}, E.char z⁻¹ ∂(lambda (μ v))) / v.logNorm

def readArch (v : InfinitePlace F) : Multiset ℂ :=
  Function.invFun radial fun a b =>
    ∫ z in {z | z.1.toAdd ∈ Ioc a.val b.val}, E.char z⁻¹ ∂(μ v)


/-- Euler data (geometric convention, hence inverse in the character). -/
def readEuler : EulerData F where
  roots := readRoots μ E
  arch := readArch μ E
  conductor := Real.exp (E.dim * Real.log |(discr F : ℝ)| +
    ∑ᶠ v : FinPlace F, readArtin μ E v * v.logNorm)
  conductor_pos := Real.exp_pos _

end Nu

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [FullLocal K]

/-- Recovery properties: each averaged measure is a particular restriction
of their sum, using the compact-place fibers; these separate measures
give the Euler data for any parameter (unitary or not).
-/
class NuLaw : Prop where
  separate {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      (v : Place F) :
    (Measure.sum (nu K ι)).restrict (Nu.label K ι v) = nu K ι v
  artin {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      (E : Param (ZF K ι)) (v : FinPlace F) :
    (E.comp (Prolong.std K ι v).locFin).artin = Nu.readArtin (nu K ι) E v
  read {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      (E : Param (ZF K ι)) :
    E.fullEuler = Nu.readEuler (nu K ι) E

end OAI.NumberTheory.Langlands.FundamentalCurve
