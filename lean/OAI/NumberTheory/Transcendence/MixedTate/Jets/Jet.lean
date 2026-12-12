module

public import Mathlib.Analysis.Complex.Basic

public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Analysis.Analytic.Basic

/-!
# Jet algebra

Functions on the rth infinitesimal neighborhood of zero in affine space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups

/-- Taylor polynomials with complex coefficients, modulo order `r+1`. -/
def Jet (ι : Type) (r : ℕ) :=
  MvPolynomial ι ℂ ⧸ (MvPolynomial.idealOfVars ι ℂ ^ (r+1))

namespace Jet

variable {ι : Type} {r : ℕ}

instance : CommRing (Jet ι r) :=
  inferInstanceAs <| CommRing (MvPolynomial ι ℂ ⧸ _)
instance : Algebra ℂ (Jet ι r) :=
  inferInstanceAs <| Algebra ℂ (MvPolynomial ι ℂ ⧸ _)

def mk (r : ℕ) : MvPolynomial ι ℂ →ₐ[ℂ] Jet ι r :=
  Ideal.Quotient.mkₐ ℂ _

def X (r : ℕ) (i : ι) : Jet ι r :=
  mk r (MvPolynomial.X i)

theorem mk_surjective (r : ℕ) : Function.Surjective (mk (ι := ι) r) :=
  Ideal.Quotient.mkₐ_surjective _ _

@[simp] theorem mk_X (i : ι) : mk r (MvPolynomial.X i) = X r i := rfl

@[simp] theorem mk_C (c : ℂ) :
    mk r (MvPolynomial.C c) = algebraMap ℂ (Jet ι r) c :=
  (mk _).commutes _

theorem mk_eq_zero {p : MvPolynomial ι ℂ} :
    mk r p = 0 ↔ ∀ d : ι →₀ ℕ, d.degree ≤ r → p.coeff d = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  simp only [MvPolynomial.mem_pow_idealOfVars_iff', Nat.lt_succ_iff]

def coeff (d : ι →₀ ℕ) : Jet ι r →ₗ[ℂ] ℂ :=
  if hd : d.degree ≤ r then
    ((MvPolynomial.idealOfVars ι ℂ ^ (r+1)).restrictScalars ℂ).liftQ (MvPolynomial.lcoeff ℂ d)
      (fun _ hp => (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr hd))
  else 0

theorem coeff_mk {d : ι →₀ ℕ} (hd : d.degree ≤ r) (p : MvPolynomial ι ℂ) :
    coeff d (mk r p) = p.coeff d := by
  erw [coeff, dite_eq_left hd]
  rfl

theorem coeff_eq_zero {d : ι →₀ ℕ} (hd : ¬d.degree ≤ r) (z : Jet ι r) :
    coeff d z = 0 := by erw [coeff, dite_eq_right hd]; rfl

@[ext] theorem ext {x y : Jet ι r}
    (h : ∀ d : ι →₀ ℕ, d.degree ≤ r → coeff d x = coeff d y) : x = y := by
  obtain ⟨p,rfl⟩ := mk_surjective r x
  obtain ⟨q,rfl⟩ := mk_surjective r y
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  intro d hd
  simpa [coeff_mk hd, sub_eq_zero] using h d hd

def constant : Jet ι r →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval 0) (by
    intro p hp
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_zero]
    exact (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp 0 (by simp))

@[simp] theorem constant_mk (p : MvPolynomial ι ℂ) :
    constant (mk r p) = MvPolynomial.constantCoeff p := by
  change MvPolynomial.aeval 0 p = _
  simp

@[simp] theorem constant_X (i : ι) :
    constant (X r i) = 0 := by simp [X, -mk_X]

@[simp] theorem coeff_zero (z : Jet ι r) :
    coeff 0 z = constant z := by
  obtain ⟨p,rfl⟩ := mk_surjective r z
  rw [coeff_mk (by simp), constant_mk]; rfl

instance : Nontrivial (Jet ι r) := constant.toRingHom.domain_nontrivial

def twistHom (σ : GalC) : Jet ι r →+* Jet ι r :=
  Ideal.Quotient.lift _ ((mk r).toRingHom.comp (MvPolynomial.map σ.toRingHom)) (by
    intro p hp
    refine mk_eq_zero.mpr fun d hd => ?_
    rw [MvPolynomial.coeff_map,
      (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr hd), map_zero])

theorem coeff_twistHom (d : ι →₀ ℕ) (σ : GalC) (z : Jet ι r) :
    coeff d (twistHom σ z) = σ (coeff d z) := by
  by_cases hd : d.degree ≤ r
  · obtain ⟨p,rfl⟩ := mk_surjective r z
    change coeff d (mk r (MvPolynomial.map σ.toRingHom p)) = _
    rw [coeff_mk hd, coeff_mk hd, MvPolynomial.coeff_map]
    rfl
  · rw [coeff_eq_zero hd, coeff_eq_zero hd, map_zero]

instance : HasSigma (Jet ι r) where
  twist σ := twistHom σ
  twist_refl _ := ext fun d _ => by rw [coeff_twistHom]; rfl
  twist_trans _ _ _ := ext fun d _ => by simp only [coeff_twistHom]; rfl

theorem coeff_twist (d : ι →₀ ℕ) (σ : GalC) (z : Jet ι r) :
    coeff d (twist σ z) = σ (coeff d z) := coeff_twistHom _ _ _

abbrev Keys (ι : Type) (r : ℕ) := {d : ι →₀ ℕ // d.degree ≤ r}

def vec : Jet ι r →ₗ[ℂ] (Keys ι r → ℂ) := LinearMap.pi fun d => coeff d.val

instance : Preaffine (Jet ι r) := .induced vec

def trunc {s : ℕ} (h : s ≤ r) : Jet ι r →ₐ[ℂ] Jet ι s :=
  Ideal.Quotient.liftₐ _ (mk s) fun _ hp => mk_eq_zero.mpr fun d hd =>
    (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hp d (Nat.lt_succ_iff.mpr (hd.trans h))

@[simp] theorem trunc_mk {s : ℕ} (h : s ≤ r) (p : MvPolynomial ι ℂ) :
    trunc h (mk r p) = mk s p := rfl

end Jet

variable {ι : Type} [Fintype ι]

open Topology Asymptotics

/-- Order-`r` Taylor polynomial, at zero. Arbitrary if none exists. -/
def jet (r : ℕ) (f : (ι → ℂ) → ℂ) : Jet ι r :=
  open scoped Classical in
  if h : ∃ p : MvPolynomial ι ℂ,
    (fun x => f x - p.eval x) =o[𝓝 0] (fun x => ‖x‖^r)
  then Jet.mk r h.choose else 0

end OAI.NumberTheory.Transcendence.MixedTate.Jets
