module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Cycles
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.ResidueGal
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The alternating product: setup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable {F E : Type} [Field F] [Field E]

def Datum.piece (P : Datum F E) : Piece F E where
  Y := P.total
  G := P.G
  right := P.right
  right_one := P.right_one
  right_mul := P.right_mul
  U := P.U

namespace CoeffSystem
variable (L : CoeffSystem F E)

def system : System F E := ⟨L.ι, fun i => (L.obj i).piece⟩

def PureDimension (d : ℕ) : Prop := ∀ i, PureDim (L.obj i).X.obj.left d

variable [NumberField F] (σ : E →+* ℂ) (v : FinPlace F)

/-- Smooth proper model and extension to it of the finite coefficient
system, over the completed local ring. Extension can even be for
complex coefficients. -/
structure GoodModel where
  data : CoeffSystem (integers v.Comp) ℂ
  identification :
    Identification ((L.map σ).change (algebraMap F v.Comp))
      (data.change (algebraMap (integers v.Comp) v.Comp))


variable {L σ v}

def GoodModel.special (M : L.GoodModel σ v) : CoeffSystem (resField v.Comp) ℂ :=
  M.data.change (IsLocalRing.residue (integers v.Comp))

end CoeffSystem

/-- Local contribution computed from the finite polynomials
in each degree: inverse in even degree, direct in odd. -/
def localZeta (d : ℕ) (p : ℕ → Polynomial ℂ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (2*d + 1),
    if Even i then (p i : PowerSeries ℂ)⁻¹ else (p i : PowerSeries ℂ)

/-- Formal Euler product. -/
def FormalProduct {ι : Type*} (P : ι → Polynomial ℂ) (Z : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, ∀ᶠ S : Finset ι in Filter.atTop,
    PowerSeries.coeff n (∏ c ∈ S, (P c : PowerSeries ℂ)⁻¹) = PowerSeries.coeff n Z

namespace CoeffSystem

def IsZeta {k : Type} [Field k] [Finite k] (L : CoeffSystem k ℂ)
    (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (Z : PowerSeries ℂ) : Prop :=
  ∀ P : L.ClosedIndex Ω → Polynomial ℂ,
    (∀ c, L.EulerFactor Ω c (P c)) → FormalProduct P Z

def GoodModel.Zeta [NumberField F] {L : CoeffSystem F E}
    {σ : E →+* ℂ} {v : FinPlace F} (M : L.GoodModel σ v) : PowerSeries ℂ → Prop :=
  M.special.IsZeta (resField (AlgClosure v.Comp))

end CoeffSystem

namespace CoeffSystem
variable [NumberField F]
  (L : CoeffSystem F E) (σ : E →+* ℂ)
  [Cohomology] [FiniteDimensionality]

/-- Intermediate results at all good places, using only raw Galois actions. -/
structure LocalResult (d : ℕ) : Prop where
  unramified {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {v} (M : L.GoodModel σ v) (away : v.p.val ≠ p) (m : ℕ) :
    (L.system.rep σ m ι).UnramifiedAt v
  zeta {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {v} (M : L.GoodModel σ v) (away : v.p.val ≠ p) :
    M.Zeta (localZeta d (fun m =>
      ((L.system.rep σ m ι).euler v.gFrob).map ι.toRingHom))
  pair {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {v} (M : L.GoodModel σ v) (away : v.p.val ≠ p)
    (i j : ℕ) (e : i+j=2*d) (n : ℕ) (hn : 0 < n) :
    (L.system.dual.rep σ j ι).char (v.gFrob ^ n) =
      ((v.q : QpBar p)^d)^n * (L.system.rep σ i ι).char ((v.gFrob ^ n)⁻¹)

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
