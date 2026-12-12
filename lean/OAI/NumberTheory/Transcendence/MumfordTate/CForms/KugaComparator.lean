module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModel
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Volume
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupClaims
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Basis
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open Groups Matrix MixedTate.Elliptic KCover MixedTate.Modular.Weight

variable {M n : ℕ}

/-- Choice of good compactification. -/
structure Space (T : KSModel M) (n : ℕ) where
  X : SchFT ℚ
  [projective : IsProjective X.π]
  j : T.toModel.kuga n ⟶ X
  [isOpen : IsOpenImmersion j.hom]
  [dominant : IsDominant j.hom]
  Label : Type
  [labelOrder : LinearOrder Label]
  D : Label → X.X.IdealSheafData
  snc : X.π.SNC D
  range : ∀ x, x ∈ Set.range j.hom ↔ ∀ i, x ∉ (D i).support

/-- Degree index. -/
abbrev middle (n : ℕ) : ℤ := (n+1 : ℕ)

variable {T : KSModel M}

namespace Space
variable (S : Space T n)

attribute [instance] projective isOpen dominant labelOrder

abbrev cell := Cell.single S.X

abbrev Frames (ι : Type) := S.cell.Frames (algebraMap ℚ ℂ) (middle n) ι

abbrev Forms := Analytic.Form (S.X.pt Qc)

abbrev res : S.Forms →ₐ[ℂ] Analytic.Form ((T.toModel.kuga n).pt Qc) :=
  Analytic.Form.pullGlobal S.j.pt (S.j.hom.regAt_an S.j.over)

/-- Characterized by the expression in coordinates on the dense open. -/
structure Represents (f : UpperHalfPlane → ℂ) (α : S.Forms) : Prop where
  closed : Analytic.Form.d α = 0
  deg : α.HasDeg (middle n)
  formula (w : KCover n) :
    inCoords w (T.toModel.unifPull (S.res α)) =
      (tatePeriod ^ (n+1) * f w.1) • Analytic.Ext.wedge (n+1) (coordCov n)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Middle Betti class of the f-form via integration. -/
def IsClass (r : S.Frames ι) (f : UpperHalfPlane → ℂ) (v : ι → ℂ) : Prop :=
  ∃ α, S.Represents f α ∧
    (Betti.restrictSmooth ℂ _).H (middle n)
        (Cell.singleB Qc ℂ (middle n) S.X (r.B v)) =
      α.integralClass (middle n)

/-- Full comparison matrix on the plane, in algebraic bases. -/
def IsPeriod (r : S.Frames ι) (f : UpperHalfPlane → ℂ) (p : GL (Fin 2) ℂ) : Prop :=
  ∃ v, S.IsClass r f v ∧ PeriodFor r.period (planeOf r.period v) p

open Arith.Local Filter

/-- Realization of a form by this space and plane. -/
structure Realizes (geo : GeoPred) (R : FrameRule ⊥ (RI ⊥))
    (f : Newform n) (r : S.Frames ι) (v : ι → ℂ) : Prop where
  geo_mem : geo ⊥ (R.obj r)
  stable (g) : g ∈ (R.obj r).group → MatStable g.val (planeOf r.period v)
  hod (t : ℂˣ × ℂˣ) : ((R.obj r).T (.hod t)).val *ᵥ v = (t.1.val ^ (n+1)) • v
  hod' (t : ℂˣ × ℂˣ) :
    let w := (kappaJump r.period).val *ᵥ v
    ((R.obj r).T (.hod t)).val *ᵥ w = (t.2.val ^ (n+1)) • w
  etale : ∀ᶠ p : Nat.Primes in cofinite,
    ∀ ℓ : Nat.Primes, ℓ ≠ p →
    ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥), IsGeoFrobK ⊥ i σ →
    ∀ b, PlaneBasis (planeOf r.period v) b →
      ∃ m : Matrix (Fin 2) (Fin 2) ℂ,
        ((R.obj r).rho ℓ σ).val * b = b * m ∧
        m.trace = (f.eps p.val)⁻¹ * f.a p ∧
        m.det = (f.eps p.val)⁻¹ * (p.val : ℂ) ^ (n+1)

/-- Assertions about the planes and periods, including existence
of a period matrix (thus true dimension two). -/
structure Valid (geo : GeoPred) (R : FrameRule ⊥ (RI ⊥))
    (f : Newform n) (r : S.Frames ι) : Prop where
  unique_class : ∃! v, S.IsClass r f v
  realizes (v) : S.IsClass r f v → S.Realizes geo R f r v
  exists_period : ∃ p, S.IsPeriod r f p
  indexed (p) : S.IsPeriod r f p → IndexedPeriod geo true ⟨n, f⟩ p

end Space

/-- KS identification, to be instantiated with the geometric systems. -/
structure KS (geo : GeoPred) (R : FrameRule ⊥ (RI ⊥)) : Prop where
  level {n : ℕ} (f : Newform n) : ∃ M, 5 ≤ M ∧ f.level ∣ M
  model {M : ℕ} : 5 ≤ M → Nonempty (KSModel M)
  space {M : ℕ} (T : KSModel M) (n : ℕ) : Nonempty (Space T n)
  frames {M n : ℕ} {T : KSModel M} (S : Space T n) : ∃ ι : FI, Nonempty (S.Frames ι)
  valid {M n : ℕ} {T : KSModel M} (S : Space T n)
    (f : Newform n) (h : f.level ∣ M)
    {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι) :
    S.Valid geo R f r

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
