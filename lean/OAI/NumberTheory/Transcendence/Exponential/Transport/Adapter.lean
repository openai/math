module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Pair
public import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart

/-!
# Adapter for paired peak drives

An internal interface to the overconvergent approximation and arithmetic
height inputs. Fixed exceptional fraction, fixed height slope. A pullback
is tested on Artin algebras, allowing a finite sum of first-order increments.
Later we can differentiate one variable at a time, yielding all orders.

The pullback runs from right to left on division labels via transpose of
the letter transport (right-to-left on lattice); on Lie coordinates via
transpose of de Rham transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open AlgebraicGeometry Filter Matrix
open scoped DualNumber

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {p : ℕ} [Fact p.Prime] (ρ : qbar →+* ℂ_[p])
variable {ι : Type}

namespace Adapter

/-! ### Tests -/

section
variable (A : Type) [CommRing A] [Algebra ℂ_[p] A]

/-- Base for Artin points. -/
abbrev base : (Sp qbar).pt A :=
  (Sp.pt ρ).map (algebraMap ℂ_[p] A)

variable {A} {G : AGp (Sp qbar)}

lemma thick_map (g : ℂ_[p][ε] →ₐ[ℂ_[p]] A) :
    (AGp.thick (Sp.pt ρ)).map g.toRingHom = base ρ A := by
  rw [AGp.thick, Scheme.pt.map_map, show g.toRingHom.comp (algebraMap ℂ_[p] ℂ_[p][ε]) =
    algebraMap ℂ_[p] A from RingHom.ext g.commutes]

/-- Vector of Lie coordinates to Lie algebra. -/
def direction [Fintype ι] (d : Module.Basis ι qbar G.ratLie) :
    (ι → ℂ_[p]) ≃ₗ[ℂ_[p]] G.Lie (Sp.pt ρ) :=
  (AGp.extendBasis _ d).equivFun.symm

/-- An Artin lift with specified increments (`v` in Lie coordinates,
`g` the maps realizing the individual square-zero increments). -/
def lift [Fintype ι] (d : Module.Basis ι qbar G.ratLie) (x : G.ratPt)
    {J : Type} [Fintype J]
    (g : J → (ℂ_[p][ε] →ₐ[ℂ_[p]] A)) (v : J → ι → ℂ_[p]) :
    G.pt (base ρ A) :=
  G.ratMap _ x + ∑ j, G.map _ (thick_map ρ (g j)) (direction ρ d (v j)).dualPt

lemma base_reduce (π : A →ₐ[ℂ_[p]] ℂ_[p]) :
    (base ρ A).map π.toRingHom = Sp.pt ρ := by
  rw [base, Scheme.pt.map_map, show π.toRingHom.comp (algebraMap ℂ_[p] A) =
    RingHom.id _ from RingHom.ext (by intro; simp), Scheme.pt.map_id]

lemma reduce_dual (π : A →ₐ[ℂ_[p]] ℂ_[p]) (g : ℂ_[p][ε] →ₐ[ℂ_[p]] A) :
    π.toRingHom.comp g.toRingHom = DualNumber.red ℂ_[p] := by
  apply RingHom.ext
  intro x
  have h : (x - algebraMap ℂ_[p] _ x.fst) ^ 2 = 0 := by ext <;> simp [sq]
  have h' := congrArg (π.comp g) h
  rw [map_pow, map_zero, sq_eq_zero_iff, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
    sub_eq_zero] at h'
  exact h'

lemma reduce_increment (π : A →ₐ[ℂ_[p]] ℂ_[p]) (g : ℂ_[p][ε] →ₐ[ℂ_[p]] A)
    (v : G.Lie (Sp.pt ρ)) :
    G.map _ (base_reduce ρ π) (G.map _ (thick_map ρ g) v.dualPt) = 0 := by
  rw [AGp.map_map, AGp.map_congr (h' := AGp.thick_red _) (reduce_dual π g)]
  exact AGp.redDual_dualPt v

variable [Fintype ι] (d : Module.Basis ι qbar G.ratLie) (x : G.ratPt)
  {J : Type} [Fintype J]
  (g : J → (ℂ_[p][ε] →ₐ[ℂ_[p]] A)) (v : J → ι → ℂ_[p])
  (π : A →ₐ[ℂ_[p]] ℂ_[p])

lemma reduce_lift :
    G.map _ (base_reduce ρ π) (lift ρ d x g v) = G.ratMap _ x := by
  simp only [lift, map_add, map_sum, AGp.map_ratMap, reduce_increment, Finset.sum_const_zero, add_zero]

include π in
lemma support_lift [IsLocalRing A] [IsLocalHom π] :
    (lift ρ d x g v).val.support = x.val.support := by
  have h := congrArg (fun P => (AGp.pt.val P).support) (reduce_lift ρ d x g v π)
  have : IsLocalHom π.toRingHom := isLocalHom_toRingHom π
  simpa only [AGp.val_map, AGp.val_ratMap, Scheme.pt.support_map] using h

end

variable [Fintype ι]

/-- Test uniform approximation error on Artin lifts with matched Lie increments.
Right chart coordinates of norm ≤1. Desired under chart membership at `x` and `y`. -/
def Approx {G H : AGp (Sp qbar)}
    (U : AChart G.alg.π) (V : AChart H.alg.π)
    (d : Module.Basis ι qbar G.ratLie) (e : Module.Basis ι qbar H.ratLie)
    (tr : Matrix ι ι ℂ_[p]) (x : G.ratPt) (y : H.ratPt)
    (f : MvPolynomial U.I ℂ_[p]) (h : MvPolynomial V.I ℂ_[p]) (error : ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormOneClass A] [NormedAlgebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A] [IsUltrametricDist A] [IsLocalRing A]
    (π : A →ₐ[ℂ_[p]] ℂ_[p]) [IsLocalHom π]
    {J : Type} [Fintype J]
    (g : J → (ℂ_[p][ε] →ₐ[ℂ_[p]] A)) (v : J → ι → ℂ_[p]),
    let x' := lift ρ d x g (fun j => trᵀ *ᵥ v j)
    let y' := lift ρ e y g v
    (∀ i, ‖V.ev y'.val i‖ ≤ 1) →
    ‖MvPolynomial.aeval (U.ev x'.val) f - MvPolynomial.aeval (V.ev y'.val) h‖ ≤ error

/-! ### Division labels -/

variable (P Q : Peak K ι) {n : ℕ}

/-- Chart on geometric fiber. -/
abbrev Chart := AChart P.geom.alg.π

/-- The discrete choice of a lift. -/
def cut (u : Q.L →+ P.L) (y : ι → ZMod n) : P.L :=
  fun i => u (Q.tag y) i / (n : ℤ)

/-- Chart membership. -/
def Here (U : Chart P) (x : ι → ZMod n) : Prop :=
  (P.gridGeom x).val.support ∈ U.U

/-- Chart coordinates. -/
def coords (U : Chart P) (x : ι → ZMod n) : U.I → qbar :=
  U.ev (P.gridGeom x).val

/-- Height bound on chart coordinates of grid points. -/
def Low (U : Chart P) (ℓ : Nat.Primes) : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, ∀ x : ι → ZMod (ℓ.1^m),
    Here P U x → Arith.affineHeight (coords P U x) ≤ C * (m+1 : ℝ)

/-- Pullback guarantee at one level; `T` is the reduced transfer. Label
matching runs right-to-left via transpose. Exceptional fraction `η`. -/
def Pulls (tr : Matrix ι ι ℂ_[p]) (T : Matrix ι ι (ZMod n))
    (u : Q.L →+ P.L) (U : Chart P) (V : Chart Q) (η C : ℝ) : Prop :=
  ∃ s : Set (ι → ZMod n),
    (sᶜ.ncard : ℝ) ≤ η * Nat.card (ι → ZMod n) ∧
    (∀ y ∈ s, Here P U (Tᵀ *ᵥ y) ∧ Here Q V y ∧
      ∀ i, ‖ρ (coords Q V y i)‖ ≤ 1) ∧
    ∀ r : ℕ, 1 ≤ r →
      ∀ f : MvPolynomial U.I ℂ_[p], f.totalDegree ≤ r → (∀ d, ‖MvPolynomial.coeff d f‖ ≤ 1) →
        ∃ h : P.L → MvPolynomial V.I qbar,
          (∀ c, SmallPoly (C * r) (h c)) ∧
          ∀ y ∈ s,
            Approx ρ U V P.dGeom Q.dGeom tr (P.gridGeom (Tᵀ *ᵥ y)) (Q.gridGeom y)
              f ((h (cut P Q u y)).map ρ) (Real.exp (-(r : ℝ)))

variable [DecidableEq ι] (X : Pair K p ι)

/-- Reduced étale transport. -/
def reduced (ℓ : Nat.Primes) (m : ℕ) : GL ι (ZMod (ℓ.1^m)) :=
  GeneralLinearGroup.map (PadicInt.toZModPow m) (X.tt ℓ)

/-- Uniform guarantees for all sufficiently large powers of ℓ.
Select charts from a fixed finite set. -/
def Uniform (u : Q.L →+ P.L) (ℓ : Nat.Primes) : Prop :=
  (∀ U, Low P U ℓ) ∧ (∀ V, Low Q V ℓ) ∧
  ∀ η : ℝ, 0 < η →
    ∃ (C : ℝ) (S : Set (Chart P × Chart Q)), S.Finite ∧
      ∀ᶠ m : ℕ in atTop, ∃ U V, (U,V) ∈ S ∧ Pulls ρ P Q X.tr.val (reduced X ℓ m).val u U V η C

end Adapter

/-- A pair of comparisons with peak adapter data. -/
def Pair.HasAdapter [DecidableEq ι] [Fintype ι] (X : Pair K p ι)
    (ρ : qbar →+* ℂ_[p]) : Prop :=
  ∃ (P Q : Peak K ι) (u : Q.L →+ P.L),
    P.Adapted ∧ Q.Adapted ∧ P.IsLetter X.left ∧ Q.IsLetter X.right ∧
    ∀ᶠ ℓ : Nat.Primes in cofinite, Adapter.Uniform ρ P Q X u ℓ

end OAI.NumberTheory.Transcendence.Exponential.Transport
