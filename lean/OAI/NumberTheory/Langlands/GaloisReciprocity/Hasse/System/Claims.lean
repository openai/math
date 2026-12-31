module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
public import OAI.NumberTheory.Langlands.PureAPI
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WD.Map

/-!
# Hasse–Weil statements

P8 `thm:hasse-parameters`, except isobar conclusion (separate), and
`thm:hasse-weil`, except comparison to the isobar's completion (separate).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

open Langlands

open AlgebraicGeometry.Langlands.EtaleTheory _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality] [HodgeTrace]
  [PeriodRings] [LocalWDData]
  (L : System F E) (σ : E →+* ℂ) (m : ℕ)
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (ι : QpBar p ≃+* ℂ) (κ : QpBar q ≃+* ℂ)

/-- Hasse–Weil factors. Uses
* actual WD roots (even in case of extensions);
* actual WD Artin conductor exponents;
* Hodge blocks computed from Hodge–Tate labels and plus dimension
  at the real places. The parameters theorem includes that these
  encode algebraic Hodge numbers. -/
def data : EulerData F := (L.rep σ m ι).pureData ι m

def poly (v : FinPlace F) : Polynomial ℂ :=
  ((L.rep σ m ι).wd v).euler.map ι.toRingHom

def blocks (v : InfinitePlace F) : Multiset HodgeBlock :=
  (L.rep σ m ι).hodgeBlocks ι m v

/-- Individual realization assertions of `thm:hasse-parameters`. -/
structure Realization : Prop where
  geometric : (L.rep σ m ι).Geometric
  weight : (L.rep σ m ι).HasWeight ι m
  ht_hodge (η : F →+* ℂ) (a : ℤ) :
    (((L.rep σ m ι).ht (ι.symm.toRingHom.comp η)).count (-a) : ℂ) = L.hodge σ η m a
  presents (v) :
    HodgeBlock.Presents (L.blocks σ m ι v) (absDegree v.Comp) m
      ((L.rep σ m ι).archHT ι v) ((L.rep σ m ι).plusDim v)
  rational (v) (n : ℕ) : (L.poly σ m ι v).coeff n ∈ σ.range

/-- Independence assertions of `thm:hasse-parameters`. -/
structure Compatibility : Prop where
  wd (v) :
    (((L.rep σ m ι).wd v).fss.map ι.toRingHom).Iso (((L.rep σ m κ).wd v).fss.map κ.toRingHom)
  conductor (v) : ((L.rep σ m ι).wd v).artin = ((L.rep σ m κ).wd v).artin
  poly (v) : L.poly σ m ι v = L.poly σ m κ v
  arch (v) : L.blocks σ m ι v = L.blocks σ m κ v
  data : L.data σ m ι = L.data σ m κ

/-- Hasse–Weil completion. -/
def completion : MerUnits := (L.data σ m ι).Lambda m

noncomputable def localValue (s : ℂ) (v : FinPlace F) : ℂ :=
  ((L.poly σ m ι v).eval ((v.q : ℂ)^(-s)))⁻¹

/-- `thm:hasse-weil` intrinsic analytic assertions.
Inherited fields from `EulerData.PureLaw`:
meromorphic continuation; precise zeros/poles constraints (RH, poles
at m/2 and m/2+1 each of order Tate rank; finite part poles likewise
at m/2+1 only). -/
structure HasseWeil : Prop extends
    EulerData.PureLaw (L.data σ m ι) m ((L.rep σ m ι).tateRank m) where
  /-- Genuine finite support of Artin factors used in the completion. -/
  support : (Function.support fun v => ((L.rep σ m ι).wd v).artin).Finite
  /-- Absolute convergence in the right half-plane. -/
  product (s : ℂ) (hs : 1 + (m:ℝ)/2 < s.re) :
    ((L.data σ m ι).L.ord s = 0) ∧
    Summable (fun v => ‖L.localValue σ m ι s v - 1‖) ∧
    HasProd (L.localValue σ m ι s) ((L.data σ m ι).L s)
  fe : ∃ ε : ℂˣ, ‖(ε:ℂ)‖ = 1 ∧
    L.completion σ m ι = MerUnits.const ε * (L.dual.completion σ m ι).reflect (m+1) ∧
    (L.SelfDual → ε = 1 ∨ ε = -1)
  selfDual : L.SelfDual → L.completion σ m ι = L.dual.completion σ m ι

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
