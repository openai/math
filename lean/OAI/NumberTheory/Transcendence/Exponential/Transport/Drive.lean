module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Pair
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Paired drive interface

Pairs of period comparisons (EP transport). An internal interface, not the transport
statement itself. The main property `Pair.Ready` lets us implement both the reference
excitation and the terminal localization in a Heisenberg construction.

* Commands acting by integral linear transformations in Betti coordinates. In the
  circuit they also act on a polynomial register, requested by the user (`View`), in
  **de Rham** coordinates.
* Frames tracking the finite (Betti, mod ℓ-power) action.
* Algebraic gates implementing these commands to the required accuracies at the
  reference comparison, with p-adic bridges to another family of gates which localize
  on small tiles for the other comparison. All modulo low rank.
* A controllability/excitation condition: on seed vectors fixed by all the comparisons
  we can synthesize, after projection onto output coordinates, any standard basis
  vector. And likewise a large multiple of each. This compensates for the size of the
  tiles needed for localization (`Box`).

The auxiliary base grows last; all rank fractions can be taken small positive constants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Filter Matrix MatrixApprox Groups PolyAction
open scoped Kronecker

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] {ℓ : Nat.Primes}
variable {ι J Y H cmd : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable [DecidableEq Y] [Fintype Y] [DecidableEq H] [Fintype H]

/-- Scales used for the construction. Exponents a ≪ B ≪ L are fixed before k. -/
structure Scale (ℓ : Nat.Primes) where
  /-- Exponent for polynomial-register degree. -/
  a : ℕ
  /-- Exponent for logarithmic accuracy. -/
  B : ℕ
  /-- Level exponent. -/
  L : ℕ
  /-- Growing index. -/
  k : ℕ

namespace Scale
variable (S : Scale ℓ)

/-- Growing base. -/
def s : ℕ := ℓ.1 ^ S.k

/-- Accuracy scale. -/
def M : ℕ := S.s ^ S.B

/-- Register degree. -/
def deg : ℕ := S.s ^ S.a

/-- Level index. -/
def level : ℕ := S.k * S.L

/-- Working modulus; also `s ^ L`. -/
abbrev N : ℕ := ℓ.1 ^ S.level

theorem s_pos : 0 < S.s := pow_pos ℓ.2.pos _
theorem M_pos : 0 < S.M := pow_pos S.s_pos _
theorem deg_pos : 0 < S.deg := pow_pos S.s_pos _
theorem N_eq : S.N = S.s ^ S.L := pow_mul _ _ _
theorem N_pos : 0 < S.N := pow_pos ℓ.2.pos _

/-- Weighted box; weight e permits a factor M^e in size. -/
def InBox (wt : J → ℕ) (c : ℕ) (x : J → ℤ) : Prop :=
  ∀ i, (x i).natAbs ≤ S.s ^ c * S.M ^ wt i

def MatInBox (wt : J → ℕ) (c : ℕ) (A : Matrix J J ℤ) : Prop :=
  ∀ i j, (A i j).natAbs * S.M ^ wt j ≤ S.s ^ c * S.M ^ wt i

/-- Both directions have bounded dilation on the weighted box. -/
def Box (wt : J → ℕ) (c : ℕ) (g : GL J ℤ) : Prop :=
  S.MatInBox wt c g.val ∧ S.MatInBox wt c (g⁻¹).val

/-- State shape. -/
abbrev State (H Y : Type) := H × Mon Y S.deg

end Scale

/-! ## Action requested by user -/

/-- de Rham coordinates of a Betti action conjugated by a comparison. -/
def dress (P : GL J ℂ) : GL J ℤ →* GL J ℂ :=
  (MulAut.conj P).toMonoidHom.comp (GeneralLinearGroup.map (Int.castRingHom ℂ))

/-- User request: the action is fed to a larger polynomial register, e.g. by acting
on several copies of the variables at once. -/
structure View (R : Pair K p J) (Y : Type) [DecidableEq Y] [Fintype Y] where
  promote {A : Type} [CommRing A] : Matrix J J A →* Matrix Y Y A
  natural {A A' : Type} [CommRing A] [CommRing A']
    (f : A →+* A') (m : Matrix J J A) : (promote m).map f = promote (m.map f)
  entries {A : Type} [CommRing A] (m : Matrix J J A) (i j : Y) :
    promote m i j = 0 ∨ promote m i j = 1 ∨ ∃ a b, promote m i j = m a b
  /-- de Rham transfer on the view. -/
  D : GL Y ℂ_[p]
  intertwine {A : Type} [CommRing A] (f : ℂ_[p] →+* A)
    {m m' : Matrix J J A} :
    R.tr.val.map f * m = m' * R.tr.val.map f →
    D.val.map f * promote m = promote m' * D.val.map f

namespace View

variable {R : Pair K p J} (v : View R Y)

/-- Polynomial action requested on the register. -/
def rep (d : ℕ) {A : Type} [CommRing A] :
    Matrix J J A →* Matrix (Mon Y d) (Mon Y d) A where
  toFun a := affMat d (v.promote a) 0
  map_one' := by rw [map_one, affMat_one]
  map_mul' a b := by rw [map_mul, affMat_mul_linear]

/-- p-adic change of coordinates on register. -/
def gauge (d : ℕ) : GL (Mon Y d) ℂ_[p] :=
  AGL.sym d (AGL.linear v.D)

variable (d : ℕ) {A A' : Type} [CommRing A] [CommRing A']

theorem rep_apply (m : Matrix J J A) :
    v.rep d m = affMat d (v.promote m) 0 := rfl

theorem gauge_val :
    (v.gauge d).val = affMat d v.D.val 0 := rfl

theorem gauge_inv_val :
    ((v.gauge d)⁻¹).val = affMat d (v.D⁻¹).val 0 := by
  unfold gauge
  rw [← map_inv, ← map_inv]
  rfl

theorem map_rep (f : A →+* A') (m : Matrix J J A) :
    (v.rep d m).map f = v.rep d (m.map f) := by
  rw [rep_apply, rep_apply, map_affMat_linear, v.natural]

theorem gauge_intertwine (f : ℂ_[p] →+* A) {m m' : Matrix J J A}
    (h : R.tr.val.map f * m = m' * R.tr.val.map f) :
    (v.gauge d).val.map f * v.rep d m =
    v.rep d m' * (v.gauge d).val.map f := by
  rw [rep_apply, rep_apply, gauge_val, map_affMat_linear,
    ← affMat_mul_linear, ← affMat_mul_linear, v.intertwine f h]

end View

/-! ## Coordinate and controllability data -/

/-- Cast a matrix from ℤ. -/
def imat (A : Type*) [Ring A] (m : Matrix ι J ℤ) : Matrix ι J A :=
  m.map (Int.castRingHom _)

/-- Cast a vector from ℤ. -/
def ivec (A : Type*) [Ring A] (e : J → ℤ) : J → A :=
  fun i => (e i : A)

/-- Projection from the auxiliary comparison to the desired output. -/
structure Projects (R : Pair K p J) (X : Pair K p ι) (π : Matrix ι J ℤ)
    (ℓ : Nat.Primes) : Prop where
  left : imat ℂ π * R.left.P.val = X.left.P.val * imat ℂ π
  right : imat ℂ π * R.right.P.val = X.right.P.val * imat ℂ π
  tr : imat ℂ_[p] π * R.tr.val = X.tr.val * imat ℂ_[p] π
  pass (δ σ : GK K) : imat ℤ_[ℓ.1] π * (R.pass ℓ δ σ).val =
    (X.pass ℓ δ σ).val * imat ℤ_[ℓ.1] π

/-- Invariant seed for excitation. -/
structure Fixed (R : Pair K p J) (ℓ : Nat.Primes) (e : J → ℤ) : Prop where
  left : R.left.P.val *ᵥ ivec ℂ e = ivec ℂ e
  right : R.right.P.val *ᵥ ivec ℂ e = ivec ℂ e
  tr : R.tr.val *ᵥ ivec ℂ_[p] e = ivec ℂ_[p] e
  pass (δ σ : GK K) : (R.pass ℓ δ σ).val *ᵥ ivec ℤ_[ℓ.1] e = ivec ℤ_[ℓ.1] e

/-- Excite `x` by a sum of commands applied to seeds, then projecting. -/
def CanExcite (R : Pair K p J) (S : Scale ℓ) (π : Matrix ι J ℤ) (wt : J → ℕ)
    (c : ℕ) (g : cmd → GL J ℤ) (x : ι → ℤ) : Prop :=
  ∃ (t : Type) (_ : Fintype t) (_ : Fintype.card t ≤ c)
    (e : t → J → ℤ) (_ : ∀ i, Fixed R ℓ (e i)) (_ : ∀ i, S.InBox wt c (e i))
    (w : t → List cmd) (_ : ∀ i, (w i).length ≤ c),
    ∑ i, π *ᵥ ((((w i).map g).prod).val *ᵥ e i) = x

/-- Require excitation of a small and a large step in every direction. -/
structure Excites (R : Pair K p J) (S : Scale ℓ) (π : Matrix ι J ℤ) (wt : J → ℕ)
    (d c : ℕ) (g : cmd → GL J ℤ) : Prop where
  low (i : ι) : CanExcite R S π wt c g (Pi.single i 1)
  high (i : ι) : CanExcite R S π wt c g (Pi.single i ((S.M : ℤ) ^ d))

/-! ## Sheets and commands -/

/-- Sheet labels H, with frames mod level. Commands (`cmd`) have ideal actions
given by a unimodular matrix and a permutation of H. -/
structure Panel (J : Type) [DecidableEq J] [Fintype J]
    (S : Scale ℓ) (H cmd : Type) where
  frame : H → GL J (ZMod S.N)
  g : cmd → GL J ℤ
  move : cmd → Equiv.Perm H

def igl (A : Type*) [CommRing A] : GL J ℤ →* GL J A :=
  GeneralLinearGroup.map (Int.castRingHom _)

/-- Reduction of passage matrix to finite level. -/
def Pair.passMod (R : Pair K p J) (ℓ : Nat.Primes) (m : ℕ) (δ σ : GK K) :
    GL J (ZMod (ℓ.1 ^ m)) :=
  GeneralLinearGroup.map (PadicInt.toZModPow m) (R.pass ℓ δ σ)

namespace Panel

variable {S : Scale ℓ} (D : Panel J S H cmd)

/-- Consistency and bounds. -/
structure Valid [Fintype cmd] (wt : J → ℕ) (c E : ℕ) : Prop where
  card : Fintype.card H ≤ S.s ^ E
  num : Fintype.card cmd ≤ c
  box (i) : S.Box wt c (D.g i)
  inverse (i) : ∃ j, D.g j = (D.g i)⁻¹ ∧ D.move j = (D.move i)⁻¹
  compat (i h) : D.frame (D.move i h) = igl _ (D.g i) * D.frame h

variable {R : Pair K p J} (v : View R Y)

/-- Ideal gate at the reference comparison. -/
def ideal (i : cmd) : Matrix (S.State H Y) (S.State H Y) ℂ :=
  of fun (h', n') (h, n) =>
    if h' = D.move i h then v.rep S.deg (dress R.left.P (D.g i)).val n' n else 0

/-- Origin of terminal tile (also includes the passage). -/
def center (u : H → GL J ℤ) (γ : GL J (ZMod S.N)) (h : H) :
    GL J (ZMod S.N) :=
  (igl _ (u h))⁻¹ * γ * D.frame h

/-- Localization condition at a terminal comparison: respecting tiles, with each
block proportional to the corresponding ideal action computed there. -/
def Localizes (u : H → GL J ℤ) (γ : GL J (ZMod S.N))
    (A : Matrix (S.State H Y) (S.State H Y) ℂ) : Prop :=
  ∀ h' h, ∃ z : ℂ, (z ≠ 0 → D.center u γ h' = D.center u γ h) ∧
    ∀ n' n, A (h', n') (h, n) =
      z * v.rep S.deg (dress R.right.P (u h' * (u h)⁻¹)).val n' n

end Panel

/-! ## Arithmetic requirements -/

/-- Gate family for all commands. -/
abbrev Gates (S : Scale ℓ) (H Y cmd : Type) :=
  cmd → Matrix (S.State H Y) (S.State H Y) qbar

/-- Left p-adic embedding. -/
def leftEmb (ρ : qbar →+* ℂ_[p]) (δ : GK K) : qbar →+* ℂ_[p] :=
  ρ.comp (δ : GQ).toAlgHom.toRingHom

/-- Right complex embedding. -/
def rightEmb (σ : GK K) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp (σ : GQ).toAlgHom.toRingHom

structure RefOK {S : Scale ℓ} {R : Pair K p J}
    (v : View R Y) (D : Panel J S H cmd)
    (ε : ℝ) (A : Gates S H Y cmd) : Prop where
  height (i) :
    Arith.affineHeight (Function.uncurry (A i)) ≤ (S.s : ℝ) ^ (S.B + 1)
  near (i) :
    Near (ε * Fintype.card (S.State H Y)) (-((S.s : ℝ) ^ (S.B - 1)))
      ((A i).map qbar.val) (D.ideal v i)

structure BridgeOK {S : Scale ℓ} (ρ : qbar →+* ℂ_[p]) {R : Pair K p J}
    (v : View R Y) (ε : ℝ) (δ : GK K) (A A' : Gates S H Y cmd) : Prop where
  height (i) :
    Arith.affineHeight (Function.uncurry (A' i)) ≤ (S.s : ℝ) ^ (S.B + 10)
  near (i) :
    Near (ε * Fintype.card (S.State H Y)) (-((S.s : ℝ) ^ (S.B + 3)))
      ((A i).map (leftEmb ρ δ))
      ((glCopies H ((v.gauge S.deg)⁻¹)).val * (A' i).map ρ *
        (glCopies H (v.gauge S.deg)).val)

/-- Terminal guarantees, at passage (`δ`, `σ`). -/
def TerminalOK {S : Scale ℓ} {R : Pair K p J}
    (v : View R Y) (D : Panel J S H cmd)
    (wt : J → ℕ) (c : ℕ) (ε : ℝ) (δ σ : GK K) (A' : Gates S H Y cmd) : Prop :=
  ∃ u : H → GL J ℤ, (∀ h, S.Box wt c (u h)) ∧
    ∀ i, ∃ Z,
      D.Localizes v u (R.passMod ℓ S.level δ σ) Z ∧
      Near (ε * Fintype.card (S.State H Y)) (-((S.s : ℝ) ^ (S.B + 12)))
        ((A' i).map (rightEmb σ)) Z

/-- Arithmetic guarantee for panel with left gates `A`. `F` can impose a fixed
field-of-definition constraint (typically we pay for this by keeping a constant positive
fraction of the embeddings). -/
structure GatesOK {S : Scale ℓ} (ρ : qbar →+* ℂ_[p]) {R : Pair K p J}
    (v : View R Y) (D : Panel J S H cmd)
    (wt : J → ℕ) (c : ℕ) (ε : ℝ) (F : IntermediateField ℚ ℂ)
    (A : Gates S H Y cmd) : Prop where
  ref : RefOK v D ε A
  passage (δ : GK K) (_ : (δ : GQ) ∈ GK F) :
    ∃ A', BridgeOK ρ v ε δ A A' ∧
      ∀ σ : GK K, (σ : GQ) ∈ GK F → TerminalOK v D wt c ε δ σ A'

/-! ## The interface -/

/-- Existence at one scale. -/
def Works (ρ : qbar →+* ℂ_[p]) (S : Scale ℓ) {R : Pair K p J}
    (π : Matrix ι J ℤ) (wt : J → ℕ) (d c E : ℕ)
    (v : View R Y) (ε : ℝ) (F : IntermediateField ℚ ℂ) : Prop :=
  ∃ (H cmd : Type) (_ : DecidableEq H) (_ : Fintype H) (_ : Nonempty H)
    (_ : Fintype cmd)
    (D : Panel J S H cmd),
    D.Valid wt c E ∧
    Excites R S π wt d c D.g ∧
      ∃ A, GatesOK ρ v D wt c ε F A

/-- `R` works as auxiliary comparison at ℓ; max weight d. -/
def Driveable (ρ : qbar →+* ℂ_[p]) (ℓ : Nat.Primes)
    (R : Pair K p J) (π : Matrix ι J ℤ) (wt : J → ℕ) (d : ℕ) : Prop :=
  ∃ c : ℕ, ∀ᶠ a : ℕ in atTop, ∀ᶠ B : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
    ∃ E : ℕ,
      ∀ (Y : Type) [DecidableEq Y] [Fintype Y] (v : View R Y) (ε : ℝ), 0 < ε →
        ∃ F : IntermediateField ℚ ℂ, NumberField F ∧
          ∀ᶠ k in atTop, Works ρ (⟨a, B, L, k⟩ : Scale ℓ) π wt d c E v ε F

/-- Paired drive supply property. -/
def Pair.Ready (X : Pair K p ι) (ρ : qbar →+* ℂ_[p]) : Prop :=
  ∀ᶠ ℓ : Nat.Primes in cofinite,
    ∃ (J : Type) (_ : DecidableEq J) (_ : Fintype J)
      (R : Pair K p J) (π : Matrix ι J ℤ) (wt : J → ℕ) (d : ℕ),
      Projects R X π ℓ ∧ (∀ i, wt i ≤ d) ∧ Driveable ρ ℓ R π wt d

end OAI.NumberTheory.Transcendence.Exponential.Transport
