module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Basis
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- KS packet of weight n+2 for all forms with level dividing M. -/
structure Packet (X : Sys ⊥ ι) (n M : ℕ) where
  hol : Newform n → ι → ℂ
  rat : IsRationalPoint ℚ (X.jump kappa)
  ne_zero (f : Newform n) : f.level ∣ M → hol f ≠ 0
  hod (f : Newform n) : f.level ∣ M → ∀ t : HT,
    (X.T (.hod t)).val *ᵥ hol f = (t.1.val ^ (n + 1)) • hol f
  hod' (f : Newform n) : f.level ∣ M → ∀ t : HT,
    (X.T (.hod t)).val *ᵥ ((X.jump kappa).val *ᵥ hol f) =
      (t.2.val ^ (n + 1)) • ((X.jump kappa).val *ᵥ hol f)
  jump (f : Newform n) : f.level ∣ M → ∀ σ : GalC,
    (X.jump σ).val *ᵥ twist σ (hol f) = hol (f.gal (galCEqv σ))
  betti (f : Newform n) : f.level ∣ M → ∀ σ : GalC,
    twist σ (hol f) ∈ planeOf X.P (hol (f.gal (galCEqv σ)))

namespace Packet

variable {X : Sys ⊥ ι} {n M : ℕ} (A : Packet X n M)

def anti (f : Newform n) : ι → ℂ :=
  (X.jump kappa).val *ᵥ A.hol f

def plane (f : Newform n) : Submodule ℂ (ι → ℂ) :=
  planeOf X.P (A.hol f)

lemma plane_def (f : Newform n) :
    A.plane f = Submodule.span ℂ {A.hol f, A.anti f} := rfl

def pair (f : Newform n) : Matrix ι (Fin 2) ℂ :=
  .of (fun i => ![A.hol f i, A.anti f i])

abbrev Period (f : Newform n) (p : GL (Fin 2) ℂ) : Prop :=
  PeriodFor X.P (A.plane f) p

/-- Further properties to be deduced. -/
structure Full : Prop where
  stable (f : Newform n) (hf : f.level ∣ M) {g} (hg : g ∈ X.group) :
    MatStable g.val (A.plane f)
  exists_period (f : Newform n) (hf : f.level ∣ M) : ∃ p, A.Period f p

end Packet

/-- Trace and determinant of the action on a plane, in any basis.
For use when the plane is stable. -/
def OnPlane (V : Submodule ℂ (ι → ℂ)) (g : GL ι ℂ) (t d : ℂ) : Prop :=
  ∀ b, PlaneBasis V b → ∀ r : GL (Fin 2) ℂ, g.val * b = b * r.val →
    r.val.trace = t ∧ r.val.det = d

/-- Good geometric Frobenius characteristic polynomials, at all sufficiently
large primes p. Group conventions index a μ-model plane by its top form f:
then Frobenius traces reflect the conjugate f. -/
def Traces {n : ℕ} (X : Sys ⊥ ι) (V : Submodule ℂ (ι → ℂ)) (f : Newform n) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (ℓ : Nat.Primes), ℓ ≠ p →
    ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥), IsGeoFrobK ⊥ i σ →
      OnPlane V (X.rho ℓ σ) ((f.eps p.val)⁻¹ * f.a p)
        ((f.eps p.val)⁻¹ * (p.val : ℂ) ^ (n + 1))

variable {X : Sys ⊥ ι} {n M : ℕ}

def Packet.EtaleTraces (A : Packet X n M) : Prop :=
  ∀ (f : Newform n), f.level ∣ M → Traces X (A.plane f) f

def Packet.CrTraces (A : Packet X n M) (φ : Phi) : Prop :=
  ∀ (f : Newform n), f.level ∣ M →
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* PadicAlgCl p,
      OnPlane (A.plane f) (X.crBetti φ p i) ((f.eps p.val)⁻¹ * f.a p)
        ((f.eps p.val)⁻¹ * (p.val : ℂ) ^ (n + 1))

/-- Input form expected by the group argument: a period matrix in some
geometric packet whose full arithmetic properties are verified. -/
def PacketExpression (geo : GeoPred) (f : Newform n) (p : GL (Fin 2) ℂ) : Prop :=
  ∃ (M : ℕ) (i : FI) (X : Sys ⊥ i) (A : Packet X n M), geo ⊥ X ∧
    f.level ∣ M ∧ A.Full ∧ A.EtaleTraces ∧ A.Period f p

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
