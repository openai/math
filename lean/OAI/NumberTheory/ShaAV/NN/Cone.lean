module

public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import Mathlib.RingTheory.Ideal.Height
import OAI.NumberTheory.ShaAV.PV.Regular
import OAI.NumberTheory.ShaAV.PV.Homogeneous
import OAI.NumberTheory.ShaAV.Inf.Eval

/-!
# Cone primes

Some elementary ways to construct chains below evaluation ideals,
using homogeneous scaling.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace SAV.NN.Cone

variable (X : AV)

/-- Homogeneous coordinate ring. -/
abbrev R := MvPolynomial X.ι ℂ ⧸ X.I

abbrev mk : MvPolynomial X.ι ℂ →ₐ[ℂ] R X := Ideal.Quotient.mkₐ ℂ _

variable {X}

lemma mk_surjective : Function.Surjective (mk X) := Ideal.Quotient.mkₐ_surjective _ _

lemma mk_eq_zero {f : MvPolynomial X.ι ℂ} : mk X f = 0 ↔ f ∈ X.I :=
  Ideal.Quotient.eq_zero_iff_mem

lemma regular {f : MvPolynomial X.ι ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (hne : X.ev f ≠ 0) :
    mk X f ∈ nonZeroDivisors (R X) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a
  obtain ⟨g, rfl⟩ := mk_surjective a
  rw [← map_mul, mk_eq_zero, mk_eq_zero]
  intro h
  rw [← sum_homogeneousComponent g]
  apply sum_mem
  intro i hi
  have hg j := homogeneousComponent_isHomogeneous j g
  have hv := PV.homogeneousComponent_mem_I h (i + d)
  rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum,
    Finset.sum_eq_single_of_mem i hi,
    homogeneousComponent_eq_self ((hg i).mul hf),
    PV.mem_I_homogeneous ((hg i).mul hf), map_mul] at hv
  · rw [PV.mem_I_homogeneous (hg i)]
    by_contra h'
    letI := X.top
    letI := X.irred
    obtain ⟨x, hx, hx'⟩ := nonempty_preirreducible_inter
      (X.isOpen_support (X.ev_mem (hg i))) (X.isOpen_support (X.ev_mem hf))
      (Function.support_nonempty_iff.mpr h') (Function.support_nonempty_iff.mpr hne)
    exact mul_ne_zero hx hx' (congrFun hv x)
  · intro j _ hji
    rw [homogeneousComponent_of_mem ((hg j).mul hf), if_neg (by omega)]

lemma one_le_height {f : MvPolynomial X.ι ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (hne : X.ev f ≠ 0) {I : Ideal (R X)} (hI : mk X f ∈ I) :
    1 ≤ I.height :=
  (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (regular hf hne)).trans
    (Ideal.height_mono ((Ideal.span_singleton_le_iff_mem _).mpr hI))

section eval
variable {S : Type} [CommRing S] [Algebra ℂ S] [Aug S] (ξ : X.Inf S)

private lemma vanish {T : Type} [CommRing T] [Algebra ℂ T] (φ : S →ₐ[ℂ] T)
    (c : T) (f : MvPolynomial X.ι ℂ) (hf : f ∈ X.I) :
    aeval (c • fun i => φ (ξ.coord i)) f = 0 := by
  rw [← sum_homogeneousComponent f, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hg := homogeneousComponent_isHomogeneous i f
  have he := PV.ev_eq_zero_of_mem_I (PV.homogeneousComponent_mem_I hf i)
  rw [PV.Inf.aeval_homogeneous_smul hg, ← comp_aeval_apply,
    ξ.vanish hg (fun y => by rw [← X.ev_apply, he]; rfl), map_zero, mul_zero]

def eval : R X →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ _ (aeval ξ.coord) fun f hf => by
    simpa using vanish ξ (.id ..) 1 f hf

lemma eval_mk (f : MvPolynomial X.ι ℂ) : eval ξ (mk X f) = aeval ξ.coord f := rfl

def m : Ideal (R X) := RingHom.ker (eval ξ)

instance [IsDomain S] : (m ξ).IsPrime := RingHom.ker_isPrime _

lemma mk_mem {f : MvPolynomial X.ι ℂ} : mk X f ∈ m ξ ↔ aeval ξ.coord f = 0 := .rfl

lemma exists_lt [IsDomain S] :
    ∃ p : Ideal (R X), p.IsPrime ∧ p < m ξ ∧ ∀ {d : ℕ} {f : MvPolynomial X.ι ℂ},
      f.IsHomogeneous d → mk X f ∈ m ξ → mk X f ∈ p := by
  let φ : S →ₐ[ℂ] Polynomial S := IsScalarTower.toAlgHom ..
  let c := (Polynomial.X : Polynomial S)
  let u := c • fun i => φ (ξ.coord i)
  let ψ := Ideal.Quotient.liftₐ X.I (aeval u) (vanish ξ φ c)
  refine ⟨RingHom.ker ψ, RingHom.ker_isPrime _, ⟨?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨f, rfl⟩ := mk_surjective a
    intro (h : aeval u f = 0)
    rw [mk_mem]
    let e := (Polynomial.aeval (R := S) (1 : S)).restrictScalars ℂ
    replace h := congrArg e h
    have hu : (fun i => e (u i)) = ξ.coord := by
      funext i
      simp [u, φ, c, e]
    rwa [map_zero, comp_aeval_apply, hu] at h
  · intro h
    let i := X.lead ξ.base
    have : aeval u (MvPolynomial.X i - 1 : MvPolynomial X.ι ℂ) = 0 :=
      h ((mk_mem ξ).mpr (by simp [i]))
    apply Polynomial.X_sub_C_ne_zero (1 : S)
    simpa [u, i, c] using this
  · intro d f hf h
    change aeval (c • _) f = 0
    rw [PV.Inf.aeval_homogeneous_smul hf, ← comp_aeval_apply, (mk_mem ξ).mp h,
      map_zero, mul_zero]

lemma le_base : m ξ ≤ m (X.liftComplex ξ.base) := by
  intro a
  obtain ⟨f, rfl⟩ := mk_surjective a
  rw [mk_mem, mk_mem]
  intro h
  replace h := congrArg Aug.res h
  rw [map_zero, comp_aeval_apply] at h
  simpa only [PV.Inf.reduce] using! h

end eval
end SAV.NN.Cone
