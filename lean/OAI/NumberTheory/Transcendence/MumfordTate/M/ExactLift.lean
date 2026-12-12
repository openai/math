module

public import OAI.NumberTheory.Transcendence.Torsion.Components
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactJourney
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath

/-!
# Arithmetic structure

A lisse lattice on the line is presented as a continuous representation
of its étale fundamental group Γ (basepoint the rational anchor,
geometric point given by qbar). Coordinates are in the Betti frame.
Analytic paths give étale paths by transport on finite étale covers.

`Lift` combines such a representation with fiber realizations. To make
the coordinates perfectly explicit we include the latter data for
every number field and path. These realizations are as in paper 1 §G.1,
including Hodge structure and p-adic comparisons. In particular we ask:
* the Galois action on the fiber is the one coming from lissity data;
* the periods in our frames are the given ones.

We use `[EtaleAnFacts]` in order to speak of the transport on covers
via analytic paths, and as usual `pp` for p-adic periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Deep Groups MeasureET ArithKit RH Matrix

structure Lift (B : L.Base) (n : Type) [DecidableEq n] [Fintype n] where
  rho : Γ B →* GL n ZHat
  fiber (K : IntermediateField ℚ ℂ) [NumberField K] (r : Route B) (hx : r.z ∈ K) :
    Sys K n

/-! ## The action on a geometric fiber -/

variable {B : L.Base}

namespace Return

/-- qbar point for an algebraic point. -/
abbrev endpoint (x : B.plane) (hx : (x : ℂ) ∈ qbar) : TracePt B.line where
  Ω := qbar
  x := ⟨x, hx⟩
  ok := by
    intro e
    apply (plane_iff _).mp x.prop
    let f : qbar →ₐ[ℚ] ℂ := qbar.val
    change Polynomial.aeval (f ⟨x,hx⟩) _ = _
    rw [Polynomial.aeval_algHom_apply, e, map_zero]

def toComplex (x : B.plane) (hx) : (endpoint x hx).Hom (cx B x) :=
  ⟨algebraMap qbar ℂ, rfl⟩

def there [EtaleAnFacts] (r : Route B) (hx) :
    Arrow B (endpoint r.x hx) :=
  (walk B r.path).trans (toComplex r.x hx).embedding.path.symm

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (x : B.plane) (hx : (x : ℂ) ∈ K)

def automorphism (σ : GK K) :
    (endpoint x (nf_le_qbar K hx)).Hom (endpoint x (nf_le_qbar K hx)) :=
  ⟨σ.val.toRingEquiv.toRingHom, (mem_GK _).mp σ.prop _ hx⟩

/-- Going to the algebraic point and back with a Galois action. -/
def loop [EtaleAnFacts] (r : Route B) (hx : r.z ∈ K) (σ : GK K) : Γ B :=
  let a := there r (nf_le_qbar K hx)
  (a.trans (automorphism r.x hx σ).embedding.path).trans a.symm

end Return

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

namespace Lift

variable (D : Lift B n)

structure Valid [EtaleAnFacts] (pp : PP) (J : Journey B n) : Prop where
  cont : Continuous D.rho
  arch (p) : (D.rho (ArithKit.arch B p)).val = (J.mon p).map (algebraMap ℤ ZHat)
  geo (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) : Geometric pp K (D.fiber K r hx)
  period (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) : (D.fiber K r hx).P = J.P r
  gal (K : IntermediateField ℚ ℂ) [NumberField K] (r hx σ ℓ) :
    (D.fiber K r hx).rhoAdic ℓ σ =
      GeneralLinearGroup.map (ZHat.localMap ℓ) (D.rho (Return.loop r hx σ))

structure Coherent (J : Journey B n) : Prop where
  route (K : IntermediateField ℚ ℂ) [NumberField K] (r : Route B) (hx : r.z ∈ K) (p) :
    (D.fiber K (pre p r) hx).IsHom (D.fiber K r hx)
      ((J.mon p).map (algebraMap ℤ ℂ))
  bigger {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] (h : K ≤ L) (r hx) :
    D.fiber L r (h hx) = (D.fiber K r hx).base h

end Lift

structure Strand.Respects (f : Strand B m n) (A : Lift B m) (D : Lift B n) : Prop where
  et (g) :
    (D.rho g).val * f.b.map (algebraMap ℤ ZHat) =
    f.b.map (algebraMap ℤ ZHat) * (A.rho g).val
  fiber (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) :
    (A.fiber K r hx).IsHom (D.fiber K r hx) (f.b.map (algebraMap ℤ ℂ))

/-- Morphism: on every aspect. The compatibility on periods
gives the de Rham realization matrix on fibers. -/
structure Strand.Morphism (f : Strand B m n)
    (J : Journey B m) (N : Potential B m) (A : Lift B m)
    (J' : Journey B n) (N' : Potential B n) (D : Lift B n) : Prop where
  betti (p) : J'.mon p * f.b = f.b * J.mon p
  connects : f.Connects J J'
  horizontal : Horizontal N N' f.d
  respects : f.Respects A D

/-- The lift is constant with value V in the new Betti lattice basis. -/
structure Lift.Constant (D : Lift B n) (V : Sys ⊥ n) (G : GL n ℚ) : Prop where
  pulled : ∃ ρ : GQ →* GL n ZHat, Continuous ρ ∧ D.rho = ρ.comp (gal B) ∧
    ∀ ℓ (σ : GK ⊥),
      V.rhoAdic ℓ σ * GeneralLinearGroup.map (algebraMap ℚ ℚ_[ℓ.val]) G =
        GeneralLinearGroup.map (algebraMap ℚ _) G *
        GeneralLinearGroup.map (ZHat.localMap ℓ) (ρ σ.val)
  fiber_iso (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) :
    (D.fiber K r hx).IsHom (V.base bot_le) (G.val.map (algebraMap ℚ ℂ))

/-- Regular singular, canonical at zero, and with valid arithmetic data. -/
structure Whole [EtaleAnFacts] (pp : PP)
    (J : Journey B n) (N : Matrix n n (Polynomial ℚ)) (D : Lift B n) : Prop where
  good : J.Good N
  valid : D.Valid pp J
  coherent : D.Coherent J

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
