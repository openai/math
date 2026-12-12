module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiniteLevelTransport
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPath
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import Mathlib.Topology.Instances.Matrix

/-!
# Matrix coordinates of étale path transport

An étale path between complex points of the toPoint transports p-adic cohomology.
The matrix in two Betti markings agrees with rational Betti transport on topological paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Groups Matrix Module

variable {ι : Type} (B : RationalPrincipalOpen ι)

namespace RationalPrincipalOpen

abbrev etalePoint (x : B.domain) : (Sp B.R).GeomPt := Arch.toGeomPt (B.toPoint x)

lemma evaluate_comp_automorphism {x y : B.domain} {σ : GalC} (h : σ ∘ x.val = y.val) :
    σ.toRingHom.comp (B.evaluate x) = B.evaluate y :=
  B.hom_ext _ _ fun i => by rw [RingHom.comp_apply,evaluate_coordinate,evaluate_coordinate]; exact congrFun h i

def conjugateEmbedding {x y : B.domain} {σ : GalC} (h : σ ∘ x.val = y.val) :
    EtEmbedding (B.etalePoint x) (B.etalePoint y) where
  hom := σ.toRingHom
  comm := by
    change Sp.map σ.toRingHom ≫ Sp.map (B.evaluate x) = Sp.map (B.evaluate y)
    rw [← Sp.map_comp, B.evaluate_comp_automorphism h]

end RationalPrincipalOpen

namespace CohomologyFamily

variable {B} (X : CohomologyFamily B) (p : Nat.Primes)
  {n : Type} {x y : B.domain}

/-- Standard fiber over a complex point. -/
abbrev etaleFiber (x : B.domain) : X.cell.Leg (B.etalePoint x) :=
  ⟨_, _, X.cell.isCart_bc _⟩

/-- Base change of a Betti class followed by comparison with its étale realization. -/
abbrev liftBettiToEtale (x : B.domain) :=
  (X.etaleFiber x).arrow.etLift p X.d (CohomologyFiber.idpt_pt (B.toPoint x))

/-- The étale classes of the rational Betti basis vectors. -/
def etaleBasisVectors (b : X.Mark n x) : n → (X.etaleFiber x).cell.ET p X.d :=
  fun i => X.liftBettiToEtale p x (b i)

lemma etaleBasisVectors_eq (b : X.Mark n x) :
    X.etaleBasisVectors p b = fun i => X.liftBettiToEtale p x (b i) := rfl

variable [DecidableEq n] [Fintype n]

def IsEtaleTransportMatrix (b : X.Mark n x) (c : X.Mark n y)
    (g : EtPath (B.etalePoint x) (B.etalePoint y)) (M : GL n ℚ_[p]) : Prop :=
  ∀ [EtCellPBC.{0}] (h : X.cell.AdicReady p X.d),
    Expresses M.val
      (fun i => h.trET (X.etaleFiber x) (X.etaleFiber y) g (X.etaleBasisVectors p b i))
      (X.etaleBasisVectors p c)

/-- Matrix in the given bases, with path on the arithmetic scheme. -/
def etaleTransportMatrix (b : X.Mark n x) (c : X.Mark n y) (g : EtPath (B.etalePoint x) (B.etalePoint y)) : GL n ℚ_[p] :=
  Classical.epsilon (X.IsEtaleTransportMatrix p b c g)

open Classical in
/-- Transport along the embedding from x to its conjugate y = σx. -/
def galoisTransportMatrix (σ : GalC) (b : X.Mark n x) (c : X.Mark n y) : GL n ℚ_[p] :=
  if h : σ ∘ x.val = y.val then X.etaleTransportMatrix p b c (B.conjugateEmbedding h).path else 1

lemma galoisTransportMatrix_eq {σ : GalC} (h : σ ∘ x.val = y.val) (b : X.Mark n x) (c : X.Mark n y) :
    X.galoisTransportMatrix p σ b c = X.etaleTransportMatrix p b c (B.conjugateEmbedding h).path := dite_eq_left h

def complexTransportMatrix (σ : GalC) (b : X.Mark n x) (c : X.Mark n y) : GL n ℂ :=
  GeneralLinearGroup.map (Arith.Local.stdEmb p) (X.galoisTransportMatrix p σ b c)

/-- Integral lift, used for integral bases. -/
def integralEtaleTransportMatrix (b : X.Mark n x) (c : X.Mark n y)
    (g : EtPath (B.etalePoint x) (B.etalePoint y)) : GL n ℤ_[p] :=
  Classical.epsilon (fun M =>
    GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) M = X.etaleTransportMatrix p b c g)

attribute [irreducible] etaleBasisVectors etaleTransportMatrix galoisTransportMatrix integralEtaleTransportMatrix

variable (n)

structure EtalePathMatrixProperties : Prop where
  basis {x : B.domain} (b : X.Mark n x) : FormsBasis ℚ_[p] (X.etaleBasisVectors p b)
  lattice {x : B.domain} {b : X.Mark n x} (hb : X.Integral b) :
    ∃ e : Basis n ℚ_[p] ((X.etaleFiber x).cell.ET p X.d),
      OAI.NumberTheory.Transcendence.IntegralBasis ((X.etaleFiber x).cell.etTower p X.d).toRat e ∧
      ∀ i, e i = X.etaleBasisVectors p b i
  agrees {x y : B.domain} (b : X.Mark n x) (c : X.Mark n y) (g) :
    X.IsEtaleTransportMatrix p b c g (X.etaleTransportMatrix p b c g)
  refl {x : B.domain} (b : X.Mark n x) : X.etaleTransportMatrix p b b (.refl _) = 1
  trans {x y z : B.domain} (b : X.Mark n x) (c : X.Mark n y) (d : X.Mark n z)
      (g : EtPath (B.etalePoint x) (B.etalePoint y)) (h : EtPath (B.etalePoint y) (B.etalePoint z)) :
    X.etaleTransportMatrix p b d (g.trans h) = X.etaleTransportMatrix p c d h * X.etaleTransportMatrix p b c g
  continuous {x y : B.domain} (b : X.Mark n x) (c : X.Mark n y) : Continuous (X.etaleTransportMatrix p b c)
  integral {x y : B.domain} {b : X.Mark n x} {c : X.Mark n y}
      (hb : X.Integral b) (hc : X.Integral c) (g) :
    GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (X.integralEtaleTransportMatrix p b c g) = X.etaleTransportMatrix p b c g
  arch [EtaleAnFacts] {x y : B.domain} (b : X.Mark n x) (c : X.Mark n y)
      (q : Path.Homotopic.Quotient x y) :
    X.etaleTransportMatrix p b c (Arch.path B.toPoint q) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (LinearEquiv.toGL b c (X.transport ℚ q))

end CohomologyFamily

class EtalePathMatrixTheory : Prop where
  an : EtaleAnFacts
  pbc : EtCellPBC.{0}
  ready [EtCellPBC.{0}] {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B) :
    X.cell.FullReady X.d
  matrix_properties {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (X : CohomologyFamily B) (p : Nat.Primes)
      (n : Type) [DecidableEq n] [Fintype n] : X.EtalePathMatrixProperties p n

namespace CohomologyFamily

variable [EtalePathMatrixTheory] [Fintype ι] {B} (X : CohomologyFamily B) (p : Nat.Primes)
  {n : Type} [DecidableEq n] [Fintype n] {x y z : B.domain}

lemma etaleTransportMatrix_refl (b : X.Mark n x) : X.etaleTransportMatrix p b b (.refl _) = 1 :=
  (EtalePathMatrixTheory.matrix_properties X p n).refl b

lemma etaleTransportMatrix_trans (b : X.Mark n x) (c : X.Mark n y) (d : X.Mark n z)
    (g : EtPath (B.etalePoint x) (B.etalePoint y)) (h : EtPath (B.etalePoint y) (B.etalePoint z)) :
    X.etaleTransportMatrix p b d (g.trans h) = X.etaleTransportMatrix p c d h * X.etaleTransportMatrix p b c g :=
  (EtalePathMatrixTheory.matrix_properties X p n).trans ..

lemma etaleTransportMatrix_symm (b : X.Mark n x) (c : X.Mark n y)
    (g : EtPath (B.etalePoint x) (B.etalePoint y)) :
    X.etaleTransportMatrix p c b g.symm = (X.etaleTransportMatrix p b c g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← etaleTransportMatrix_trans, Site.FPath.trans_symm, etaleTransportMatrix_refl])

lemma continuous_etaleTransportMatrix (b : X.Mark n x) (c : X.Mark n y) : Continuous (X.etaleTransportMatrix p b c) :=
  (EtalePathMatrixTheory.matrix_properties X p n).continuous ..

lemma map_integralEtaleTransportMatrix {b : X.Mark n x} {c : X.Mark n y}
    (hb : X.Integral b) (hc : X.Integral c) (g) :
    GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (X.integralEtaleTransportMatrix p b c g) = X.etaleTransportMatrix p b c g :=
  (EtalePathMatrixTheory.matrix_properties X p n).integral hb hc g

lemma etaleTransportMatrix_arch [EtaleAnFacts] (b : X.Mark n x) (c : X.Mark n y)
    (q : Path.Homotopic.Quotient x y) :
    X.etaleTransportMatrix p b c (Arch.path B.toPoint q) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (LinearEquiv.toGL b c (X.transport ℚ q)) :=
  (EtalePathMatrixTheory.matrix_properties X p n).arch ..

lemma etaleTransportMatrix_transportFrame [EtaleAnFacts] (b : X.Mark n x) (q : Path.Homotopic.Quotient x y) :
    X.etaleTransportMatrix p b (X.transportFrame q b) (Arch.path B.toPoint q) = 1 := by
  have l : LinearEquiv.toGL b (X.transportFrame q b) (X.transport ℚ q) = 1 := by
    ext i j
    rw [LinearEquiv.val_toGL, LinearMap.toMatrix_apply, LinearEquiv.coe_coe, ← X.transportFrame_apply]
    simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [etaleTransportMatrix_arch,l,map_one]

lemma galoisTransportMatrix_one (b : X.Mark n x) : X.galoisTransportMatrix p 1 b b = 1 := by
  rw [galoisTransportMatrix_eq X p (show (1 : GalC) ∘ x.val = x.val from rfl)]
  change X.etaleTransportMatrix p b b (EtEmbedding.id _).path = _
  rw [EtEmbedding.id_path, etaleTransportMatrix_refl]

lemma galoisTransportMatrix_mul {σ τ : GalC} (h : σ ∘ x.val = y.val) (k : τ ∘ y.val = z.val)
    (b : X.Mark n x) (c : X.Mark n y) (d : X.Mark n z) :
    X.galoisTransportMatrix p (τ * σ) b d = X.galoisTransportMatrix p τ c d * X.galoisTransportMatrix p σ b c := by
  have u : (τ * σ) ∘ x.val = z.val := by rw [← k, ← h]; rfl
  rw [galoisTransportMatrix_eq X p u, galoisTransportMatrix_eq X p k, galoisTransportMatrix_eq X p h, ← etaleTransportMatrix_trans, ← EtEmbedding.comp_path]
  rfl

end CohomologyFamily
end OAI.NumberTheory.Transcendence.IteratedPeriods
