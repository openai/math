module

public import Mathlib.LinearAlgebra.Semisimple
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.PolygonStatement

/-!
# Further Hodge results: monodromy, ties, projective image
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands
open WeilDegree

namespace FRep

variable {k G : Type} [Field k] [Group G] (X : FRep k G)

/-- Complete stable flag exists. -/
def HasFullFlag : Prop :=
  ∃ f : ℕ → X.Subrep, Monotone f ∧ ∀ i ≤ X.dim, (X.sub (f i)).dim = i

/-- Finite image modulo scalar. -/
def ProjectivelyFinite : Prop :=
  ∃ s : Finset G, ∀ g, ∃ h ∈ s, ∃ a : kˣ, X.ρ g = (a : k) • X.ρ h

end FRep

variable [PeriodRings] [LocalWDData] {p : ℕ} [Fact p.Prime]

namespace FRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (X : FRep (QpBar p) (AbsGal K))

/-- Over a finite local extension. (A local field embedding is finite.) -/
def Potentially (P : {L : Type} → [NontriviallyNormedField L] → [LocalFld L] →
    [IsUltrametricDist L] → FRep (QpBar p) (AbsGal L) → Prop) : Prop :=
  ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
    (i : ClosureHom K L), Isometry i.base ∧ P (X.galRes i)

/-- Crystalline character times an unramified representation with unipotent Frobenius. -/
def CrisTimesUnipotent : Prop :=
  ∃ (h : (resChar K).val = p) (C U : FRep (QpBar p) (AbsGal K)),
    C.IsContinuous ∧ C.dim = 1 ∧ C.CrisAdmissible (pGal K p h) ∧
    U.IsContinuous ∧ U.Unramified ∧ IsNilpotent (U.ρ (AbsGal.aFrob K) - 1) ∧
    X.Iso (C.tensor U)

end FRep

variable {F : Type} [Field F] [NumberField F] (X : FRep (QpBar p) (AbsGal F))
  (v : FinPlace F) (g : LocalWeil v.Comp) (i : QpBar p →+* ℂ)

namespace WeightMonodromy

open Analysis.Langlands Extensions

/-- `[a,b)` a maximal interval of constant slopes. Contact at two consecutive
indices (or one interior index) suffices to force contact across it.
In particular this includes horizontal length one when both ends touch. -/
structure Tied (L H : Multiset ℝ) (a b : ℕ) : Prop where
  lt : a < b
  le : b ≤ L.card
  left : L.HasBreak a
  right : L.HasBreak b
  eq : L.orderStat a = L.orderStat (b - 1)
  touch : (∃ k, a < k ∧ k < b ∧ L.lowSum k = H.lowSum k) ∨
    (∀ k, a ≤ k → k ≤ b → L.lowSum k = H.lowSum k)

/-- Conclusions on a tied interval's subquotient. -/
structure TiedPiece (a b : ℕ) (Y : FRep (QpBar p) (AbsGal v.Comp)) : Prop where
  dim : Y.dim = b - a
  roots : Y.localWD.r.roots g = ((X.wd v).r.roots g).filter fun x =>
    complexExp v.q i x = (X.wdExponents v g i).orderStat a
  div : ∀ x ∈ Y.localWD.r.roots g, ∀ y ∈ Y.localWD.r.roots g, IsOfFinOrder (x / y)
  mono : Y.localWD.N = 0
  labels (τ : PEmbedding p v.Comp) :
    Y.localHT τ = Multiset.replicate (b - a) (((X.loc v).localHT τ).orderStat a)
  pot (h : v.p.val = p) : Y.Potentially fun Z => Z.CrisTimesUnipotent

/-- Unnormalized moment for the cubic bound. -/
def cubic (b : Multiset ℕ) : ℝ :=
  (b.map fun d : ℕ => (d : ℝ) ^ 3 - d).sum

def sqBound (H : Multiset ℝ) (w : ℝ) : ℝ :=
  12 * (H.map fun x => (x - w / 2) ^ 2).sum

/-- Size and cubic bounds. -/
structure CubicBounds (w : ℝ) : Prop where
  sizes : ∀ d ∈ (X.wd v).monoSizes, (d : ℝ) - 1 ≤
    min (w - 2 * X.meanHT.orderStat 0) (2 * X.meanHT.orderStat (X.dim - 1) - w)
  cubic_le : cubic (X.wd v).monoSizes ≤ sqBound X.meanHT w
  cubic_eq : cubic (X.wd v).monoSizes = sqBound X.meanHT w ↔ X.wdExponents v g i = X.meanHT

/-- Further Hodge conclusions at `v`. -/
structure HodgeFurther : Prop where
  rank_sizes (m : ℕ) :
    Module.finrank (QpBar p) (LinearMap.range ((X.wd v).N ^ m)) =
      ((X.wd v).monoSizes.map (· - m)).sum
  rank_grades (m : ℕ) :
    Module.finrank (QpBar p) (LinearMap.range ((X.wd v).N ^ m)) =
      ((X.wd v).grades.filter ((m : ℤ) ≤ ·)).card + ((X.wd v).grades.filter ((m : ℤ) < ·)).card
  nil {l : ℕ} [Fact l.Prime] (hl : v.p.val = l) (P : QpBar p →+* QpBar l) :
    let H := X.fiberHT v P
    (X.wd v).N ^ (⌊H.orderStat (X.dim - 1) - H.orderStat 0⌋₊ + 1) = 0
  cubic {w : ℚ} (hp : X.FactorsArith w) : CubicBounds X v g i w
  ties {a b : ℕ} (h : Tied (X.wdExponents v g i) X.meanHT a b) :
    ∃ (ha : a ∈ X.contacts v g i) (hb : b ∈ X.contacts v g i),
      ∀ f : X.ContactFlag v g i,
        TiedPiece X v g i a b ((X.loc v).subquot (f.step ⟨a, ha⟩) (f.step ⟨b, hb⟩))
  flag (h : X.wdExponents v g i = X.meanHT) :
    (X.loc v).Potentially fun Y => Y.HasFullFlag
  proj {w : ℚ} (hp : X.FactorsArith w) (hn : (X.wd v).N = 0)
    {k} (hk : 0 < k) (hk' : k < X.dim)
    (he : (X.wdExponents v g i).lowSum k = X.meanHT.lowSum k) :
      X.ProjectivelyFinite

/-- Global image consequences (including and strengthening `Z:finite`). -/
structure HodgeImage : Prop where
  finite (t : ℤ) :
    X.HTRange t t ↔ (Set.range (X.tate (-t)).ρ).Finite
  proj : X.ProjectivelyFinite ↔ ∀ τ, ∃ t, X.ht τ = Multiset.replicate X.dim t
  wd (h : X.ProjectivelyFinite) (v : FinPlace F) :
    (X.wd v).N = 0 ∧ ∀ g, Module.End.IsSemisimple ((X.wd v).r.ρ g)

/-- The unramified Fontaine–Mazur assertion. -/
def UnramifiedFontaineMazur : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)),
    X.IsContinuous → X.FinitelyRamified →
      (∀ v : FinPlace F, v.p.val = p → X.UnramifiedAt v) →
      (Set.range X.ρ).Finite

class HodgeMoreAPI : Prop where
  further {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (v : FinPlace F) (g : LocalWeil v.Comp) (hg : deg g = 1) (i : QpBar p →+* ℂ) :
      HodgeFurther X v g i
  image {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) : HodgeImage X
  ufm : UnramifiedFontaineMazur

end WeightMonodromy
end OAI.NumberTheory.Langlands
