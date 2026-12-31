module

public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Sampler: algebraic relay from a budget in the Chow group

Interface for the geometry of a based projection of a germ, counting solutions on
certain selected vertical branches, adapted to deperfection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open Wall AG Space _root_.CategoryTheory
open scoped Polynomial

abbrev J (σ ρ : Type) := σ ⊕ ρ
abbrev I (σ ρ : Type) := Option (J σ ρ)
abbrev Base (G : Ground) (σ ρ : Type) := MvPolynomial (I σ ρ) G.k

def join {σ ρ A : Type} (t : A) (w : σ → A) (z : ρ → A) : I σ ρ → A
  | none => t
  | some (.inl i) => w i
  | some (.inr i) => z i

variable {G : Ground} {σ ρ : Type}

/-- Algebraic input: functions on the germ, site and selection. -/
structure Raw (G : Ground) (σ ρ : Type) where
  R : G.Alg
  t : R
  w : σ → R
  z : ρ → R
  S : ρ → R
  x : R →ₐ[G.k] G.k
  sel : Set (Spec R).Pt

namespace Raw

variable (D : Raw G σ ρ)

def site : pt G.k ⟶ Spec D.R :=
  (ptIso _).hom ≫ Spec.map (CommAlgCat.ofHom D.x)

def ts : (QC.unit (Spec D.R)).Sec :=
  ⟨fun (y : D.R ⟶ _) => y D.t, by rintro _ _ _ _ _ rfl; rfl⟩

def raw : Spec D.R ⟶ G.unitFlat (I σ ρ) :=
  ⟨fun (y : D.R ⟶ _) => ((), fun i => y (join D.t D.w D.z i)), fun _ _ => rfl⟩

def cut : Spec D.R ⟶ G.unitFlat (J σ ρ) :=
  ⟨fun (y : D.R ⟶ _) => ((), fun i => y (Sum.elim D.w D.S i)), fun _ _ => rfl⟩

def Centered : Prop :=
  D.x D.t = 0 ∧ (∀ i, D.x (D.w i) = 0) ∧ (∀ i, D.x (D.z i) = 0) ∧ ∀ i, D.x (D.S i) = 0

end Raw

section

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)]
  [ChartChow G.k]

/-- Witnessing a calibrated budget: the geometric hypotheses of the relay. -/
structure Geometry (D : Raw G σ ρ) where
  perfect : PerfectQP (Spec D.R)
  centered : D.Centered
  U : Space G.k
  j : U ⟶ Spec D.R
  opened : OpenImm j
  complement : Set.range (ptMap j) = D.ts.zeroSetᶜ
  dense : DenseRange (ptMap j)
  chart : U ⟶ G.meadow (I σ ρ)
  coords : chart ≫ G.meadowFlat _ = j ≫ D.raw
  etale : Etale chart
  Y : Space G.k
  special : PerfectQP Y
  i : Y ⟶ Spec D.R
  closed : ClosedImm i
  range : Set.range (ptMap i) = D.ts.zeroSet
  y : pt G.k ⟶ Y
  lift : y ≫ i = D.site
  iso : IsolatedAt (i ≫ D.cut) y

structure Geometry.Lands {D : Raw G σ ρ} (H : Geometry D)
    (a : CH (Spec D.R)) (b : CH H.Y) : Prop where
  [good : Good (Spec D.R)]
  a_grade : a ∈ grade _ (Nat.card (I σ ρ))
  a_oriented : (flatOp H.j).eval a = (G.chartOp _ H.chart).eval (ptClass G.k)
  b_grade : b ∈ grade _ (Nat.card (J σ ρ))
  selected (p : H.Y.Pt) : HasDim p (Nat.card (J σ ρ)) → ptMap H.i p ∈ D.sel →
    topCoeff H.Y p b = topCoeff H.Y p ((eulerAt D.ts H.i).eval a)
  excluded (p : H.Y.Pt) : HasDim p (Nat.card (J σ ρ)) → ptMap H.i p ∉ D.sel →
    topCoeff H.Y p b = 0

def Geometry.budget {D : Raw G σ ρ} (H : Geometry D) (b : CH H.Y) : ℚ :=
  localDegree (H.i ≫ D.cut) H.y b (fundamental _)

end

/-- Tightly counted projection polynomial, with solution coordinates rational in the
projected data and the root. -/
structure Relay (D : Raw G σ ρ) where
  e : ℕ
  t : D.R
  w : σ → D.R
  z : ρ → D.R
  h : D.R
  χ : Polynomial (Base G σ ρ)
  F : Polynomial (Base G σ ρ)
  Fc : Polynomial (Base G σ ρ)
  Δ : Base G σ ρ
  numer : ρ → Polynomial (Base G σ ρ)

namespace Relay

variable {D : Raw G σ ρ} (P : Relay D)

def q : ℕ := G.p ^ P.e

/-- Adjusted functions; the adjustment retains the original special fiber germ
and ensures separable projection equations. -/
def S (i : ρ) : D.R := D.S i + D.t * P.z i

def coords : I σ ρ → D.R := join P.t P.w P.S

def base : Base G σ ρ →ₐ[G.k] D.R := MvPolynomial.aeval P.coords

def cost : ℕ :=
  (P.F.map (MvPolynomial.aeval (fun _ => (0 : G.k))).toRingHom).rootMultiplicity 0

end Relay

open IsLocalRing

def Raw.Closes (D : Raw G σ ρ) {V : Type} [CommRing V] [IsLocalRing V] [Algebra G.k V]
    (y : D.R →ₐ[G.k] V) : Prop :=
  ∀ r, D.x r = 0 → y r ∈ maximalIdeal V

def Raw.point (D : Raw G σ ρ) {K : Type} [Field K] [Algebra G.k K] (y : D.R →ₐ[G.k] K) :
    (Spec D.R).Pt :=
  Space.point (CommAlgCat.ofHom y : Spec D.R (CommAlgCat.of _ K)) ⊥

structure Relay.Works {D : Raw G σ ρ} (P : Relay D) : Prop where
  pow_t : P.t ^ P.q = D.t
  pow_w (i : σ) : P.w i ^ P.q = D.w i
  pow_z (i : ρ) : P.z i ^ P.q = D.z i
  center : D.x P.h = 0
  root : (P.χ.map P.base.toRingHom).IsRoot P.h
  rat (i : ρ) : P.base P.Δ * P.z i =
    ((P.numer i).map P.base.toRingHom).eval P.h
  ne : P.Δ ≠ 0
  monic : P.χ.Monic
  separable {K : Type} [Field K] [Algebra G.k K] (v : Base G σ ρ →ₐ[G.k] K) :
    v P.Δ ≠ 0 → (P.χ.map v.toRingHom).Separable
  F_monic : P.F.Monic
  Fc_monic : P.Fc.Monic
  congr : Polynomial.C (MvPolynomial.X none) ∣ P.χ - P.F * P.Fc
  selected {K : Type} [Field K] [Algebra G.k K] (y : D.R →ₐ[G.k] K)
      (near : D.point y ⤳ bpt D.site) (zero : y P.t = 0)
      (generic : AlgebraicIndependent G.k (fun i => y (P.coords (some i)))) :
    let v := (y.comp P.base).toRingHom
    ((P.F.map v).IsRoot (y P.h) ↔ D.point y ∈ D.sel) ∧
      ((P.Fc.map v).IsRoot (y P.h) ↔ D.point y ∉ D.sel)
  lift {V : Type} [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [IsLocalRing V]
      [Algebra G.k V] [PerfectRing V G.p] (v : Base G σ ρ →ₐ[G.k] V)
      (deep : ∀ i, v (MvPolynomial.X i) ∈ maximalIdeal V)
      (gen : v P.Δ ≠ 0) (H : V) (small : H ∈ maximalIdeal V)
      (solution : (P.χ.map v.toRingHom).IsRoot H) :
    ∃! y : D.R →ₐ[G.k] V, D.Closes y ∧ y.comp P.base = v ∧ y P.h = H

class API (G : Ground) [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
    [Good (pt G.k)] [ChartChow G.k] : Prop where
  relay {σ ρ : Type} [Finite σ] [Finite ρ] {D : Raw G σ ρ} (H : Geometry D) :
    ∃ P : Relay D, P.Works ∧ ∀ a b, H.Lands a b →
      (P.cost : ℚ) = (P.q : ℚ) ^ (Nat.card ρ) * H.budget b

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
