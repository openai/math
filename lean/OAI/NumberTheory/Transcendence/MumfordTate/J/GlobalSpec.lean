module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryDefs

/-!
# Congruence coloring for a system of representations (Paper 1, §J.7)

We present global cohomology classes for the central kernel by matrices
`B` such that the cocycle `g ↦ B⁻¹ g(B)` takes values in the kernel.
Local compatibility means that this cocycle, restricted to the local
Galois group, is **one of the representatives** of the boundary class.
Thus this is insensitive to the choice of representative in the global
class.

The effective step supplies a finite modulus `N` and colors mod `N`,
depending only on the covering data. Though the ambient domain is all
matrices mod `N` (invertible), the guarantee is for realized colors:
given any compatible adelic representation satisfying the hypotheses,
for each element in its image, the color is a matrix defining a global
class matching all the boundaries at large primes (above the given
threshold `b`). Moreover within each such representation, the color is
determined by those boundaries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Effective Arith.Local Filter
open scoped Classical

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
variable {K : IntermediateField ℚ ℂ}

/-- Explicit presentation of classes by algebraic matrices. -/
def alpha (B : GL n qbar) (g : GQ) : GL n qbar :=
  B⁻¹ * GeneralLinearGroup.map g.toRingHom B

/-- Restriction of a would-be cocycle to a local group. -/
def locCochain {p : Nat.Primes} (ι : qbar →+* Qpbar p)
    (a : GQ → GL n qbar) (g : GQp p) : GL n (Qpbar p) :=
  GeneralLinearGroup.map ι (a (resQ ι g))

namespace Cover
variable (c : Cover G)

def ValidColor (B : GL (Fin c.m) qbar) : Prop :=
  ∀ g, alpha B g ∈ c.Z qbar

def Compatible (p : Nat.Primes) (x : GL n ℤ_[p]) (B : GL (Fin c.m) qbar) : Prop :=
  ∀ ι : qbar →+* Qpbar p, locCochain ι (alpha B) ∈ c.boundary p x

end Cover

/-- A palette paints an adelic element from just a finite congruence. -/
structure Palette (c : Cover G) where
  N : ℕ
  nz : N ≠ 0
  paint : GL n (ZMod N) → GL (Fin c.m) qbar

instance {c : Cover G} (P : Palette c) : NeZero P.N := ⟨P.nz⟩

instance [ERep n] (c : Cover G) : ERep (Palette c) where
  task P := getE P.N ∧ₑ getE P.paint

namespace Palette
variable {c : Cover G}

def color (P : Palette c) (ρ : GK K →* GL n ZHat) (σ : GK K) :
    GL (Fin c.m) qbar :=
  P.paint (GeneralLinearGroup.map (ZHat.mod P.N) (ρ σ))

structure Valid (P : Palette c) (b : ℕ) (ρ : GK K →* GL n ZHat) : Prop where
  validColor (σ) : c.ValidColor (P.color ρ σ)
  compatible (σ) (p : Nat.Primes) : b < p.val →
    c.Compatible p (localRep ρ p σ) (P.color ρ σ)
  separate (σ τ) :
    (∀ p : Nat.Primes, b < p.val →
      c.boundary p (localRep ρ p σ) = c.boundary p (localRep ρ p τ)) →
    P.color ρ σ = P.color ρ τ

end Palette

/-- Compatibility hypothesis on conjugacy classes. -/
def OrbitAgreement (G : Model n) (ρ : GK K →* GL n ZHat) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ ι σ, IsGeoFrobK K (p := p) ι σ →
    ∃ s, s ⊆ G.pts ℂ ∧ RSys.RationalOrbit (G.group ℂ) s ∧
      ∀ ℓ, ℓ ≠ p → ssPart (realize ρ ℓ σ) ∈ s

/-- Effective palette construction (assembly node). -/
class GlobalAlgorithm : Prop where
  can : Can (
    ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ
    INPUT (G : Model n) (c : Cover G) (b : ℕ),
    ALL (_ : c.Good) (_ : ∀ p : Nat.Primes, b < p.val → c.ModGood p),
    FIND P : Palette c,
      ∀ {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (ρ : GK K →* GL n ZHat),
        IsRep G ρ → OrbitAgreement G ρ → (∀ᶠ p : Nat.Primes in cofinite, UnramifiedAt ρ p) →
        (∀ p : Nat.Primes, b < p.val → GeneratedAt c ρ p) →
        P.Valid b ρ)

lemma orbitAgreement_of_system {X : Sys K n} {φ : Phi} (hg : G.Good)
    {ρ : GK K →* GL n ZHat} (hgroup : (X.group : Set (GL n ℂ)) = G.pts ℂ)
    (hrho : ∀ p σ, X.rho p σ = realize ρ p σ)
    (h : X.FrobeniusClasses φ) :
    OrbitAgreement G ρ := by
  filter_upwards [h.classes] with p hp ι σ hσ
  obtain ⟨s, hs, hs', hs''⟩ := (hp ι).1
  have he : X.group = G.group ℂ := SetLike.coe_injective
    (hgroup.trans hg.isGroup.coe.symm)
  refine ⟨s, hgroup ▸ hs, he ▸ hs', fun ℓ hne ↦ ?_⟩
  rw [← hrho]
  exact (hs'' ι (SamePlace.refl _ _)).1 ℓ hne σ hσ

/-! `alpha B` always satisfies the cocycle law and is locally constant.
Thus validity is all that's needed to specify a cohomology class. -/

lemma eventually_GL_conj_eq {F E : Type} [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] (B : GL n E) (g : E ≃ₐ[F] E) :
    ∀ᶠ h in nhds g, GeneralLinearGroup.map h.toRingHom B =
      GeneralLinearGroup.map g.toRingHom B := by
  have : ∀ᶠ h in nhds g, ∀ i j, h (B.val i j) = g (B.val i j) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) g
  exact this.mono fun h hh ↦ Units.ext (Matrix.ext hh)

lemma eventually_alpha_eq (B : GL n qbar) (g : GQ) :
    ∀ᶠ h in nhds g, alpha B h = alpha B g := by
  unfold alpha
  filter_upwards [eventually_GL_conj_eq B g] with h hh
  rw [hh]

lemma alpha_cocycle (B : GL n qbar) (g h : GQ) :
    alpha B (g * h) = alpha B g * GeneralLinearGroup.map g.toRingHom (alpha B h) := by
  rw [alpha, alpha, alpha, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.J
