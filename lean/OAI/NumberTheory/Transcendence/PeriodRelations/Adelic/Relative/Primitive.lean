module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Evaluation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Family
public import OAI.NumberTheory.Transcendence.Torsion.Components
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Curves Filter KaehlerDifferential
open scoped Topology Polynomial LaurentSeries

attribute [local instance 2500] Ring.toIntAlgebra AddCommGroup.toIntModule

variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Groups Cell CategoryTheory Module MumfordTate Site EtSite

open Arith.Local

/-- Field-change path from x to y. -/
def Changes (σ : GalC) (x y : Pt A) : Prop :=
  σ.toRingHom.comp x.toRingHom = y.toRingHom

variable {σ : GalC} {x y : Pt A}

def Changes.emb (h : Changes σ x y) :
    EtEmbedding (Arch.toGeomPt x) (Arch.toGeomPt y) :=
  EtEmbedding.ofRing σ.toRingHom h

abbrev Changes.wire (h : Changes σ x y) : Wire x y :=
  h.emb.path

lemma Changes.source (h : Changes σ x y) :
    (Sp.map y.toRingHom).pt (Sp.pt σ.symm.toRingHom) = x := by
  rw [← h, Sp.map_pt, Sp.toRingHom_pt, ← RingHom.comp_assoc]
  simp

lemma target (y : Pt A) :
    (Sp.map y.toRingHom).pt (Sp.pt (RingHom.id ℂ)) = y := by simp

def chi (p : Nat.Primes) (σ : GalC) : ℚ_[p] :=
  cycQ p (galCRes σ)

abbrev Solid (X : Cell (SchFT A)) : Prop :=
  X.Stiff (SFT.anOver _) (ContinuousMap.id _)

variable (n) in
structure Scale (X : Cell (SchFT A)) (d : ℤ) where
  solid : Solid X
  e : Basis n A (X.HN d)
  b (x : Pt A) : Basis n ℚ (X.HB x ℚ d)
  integral (x : Pt A) : X.IntegralBasis x d (b x)

namespace Scale

variable {X : Cell (SchFT A)} {d : ℤ} (s : Scale n X d)

local notation "τ" => (2 * Real.pi * Complex.I)

/-- Is P the comparison matrix (Betti → de Rham), with twist t? -/
def Compares (t : ℤ) (u : A →+* ℂ) (P : GL n ℂ) : Prop :=
  Expresses (τ ^ (-t) • P.val)
    (X.castB (Sp.pt u) d ℚ ℂ ∘ s.b (Sp.pt u))
    (X.periodN u d ∘ s.e)

/-- Is M the integral transport matrix? -/
def Transports (p : πpath x y) (M : GL n ℤ) : Prop :=
  Expresses (inc ℚ M).val
    (s.solid.tr ℚ d p ∘ s.b x) (s.b y)

/-- Is M the adelic field-change matrix, with twist t? -/
def Conjugates (t : ℤ) (h : Changes σ x y) (M : GL n ZHat) : Prop :=
  ∀ p : Nat.Primes,
    let f := X.bc (Sp.map y.toRingHom)
    Expresses (chi p σ ^ (-t) • M.val.map (ZHat.localMap p))
      (f.etLift p d h.source ∘ s.b x)
      (f.etLift p d (target y) ∘ s.b y)

end Scale

/-- H realizes the **dual** of the target cohomology system
(degree d twisted by d). -/
def Records (Y : SchFT A) (d : ℕ) (H : System A n) : Prop :=
  HasGoodPair Y ∧
  (∀ i, Module.Flat A ((single Y).HN i)) ∧
  ∃ s : Scale n (single Y) d,
    (∀ u, s.Compares d u (glDual (H.frame (Sp.pt u)))) ∧
    (∀ {x y} (p : πpath x y), s.Transports p (glDual (H.tr p))) ∧
    (∀ {σ x y} (h : Changes σ x y), s.Conjugates d h (glDual (H.sweep h.wire)))

/-- A single probe over the given base, before splitting the punctures. -/
def Equipped (Y : SchFT A) (d : ℕ) : Prop :=
  ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (H : System A n),
    Records Y d H ∧ ∃ r : Read H Unit, Quiet r.V.toCore

/-- The primitive relative detector lemma, on an open line (may shrink)
or over a number field itself. No dimension restriction. -/
structure Primitive : Prop where
  line {K : Type} [Field K] [NumberField K] (D : K[X]) (hn : D ≠ 0)
    (Y : SchFT (GaussManin.Loc D)) (ha : IsAffine Y.X) (hs : Smooth Y.π) (d : ℕ) :
    ∃ (E : K[X]) (f : GaussManin.Loc D →+* GaussManin.Loc E),
      E ≠ 0 ∧ f.comp (algebraMap K[X] _) = algebraMap K[X] _ ∧
      Equipped (Y.baseChange (Sp.map f)) d
  point {K : Type} [Field K] [NumberField K] (Y : SchFT K)
    (ha : IsAffine Y.X) (hs : Smooth Y.π) (d : ℕ) :
    Equipped Y d
  pull_records
    {A B : Type} [CommRing A] [CommRing B]
    {n : Type} [DecidableEq n] [Fintype n] {f : A →+* B}
    {Y : SchFT A} {Z : SchFT B} (c : SFT.Cart (Sp.map f) Z Y)
    {d : ℕ} {H : System A n} :
    Records Y d H → Records Z d (H.pull f)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
