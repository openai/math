module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Occurs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

variable (χ : (Ade K)ˣ →* ℂ)
open Amp

private lemma bend (cf : Continuous f) (cc : Continuous χ)
    {A : Amp (GL2 (Ade K))} {c : ℂ} (h : A.Within {y | χ (det y) = c}) (x) :
    A.act (fun y => χ (det y) * f y) x = χ (det x) * c * A.act f x := by
  unfold act
  rw [← eval_left _ _ (by fun_prop)]
  exact h (by fun_prop) (by fun_prop) (fun y (hy : χ (det y) = _) => by
    simp only [map_mul, hy])

private lemma withinBall {p} (v : Spot K (some p))
    (h : ∀ z : v.Fˣ, ‖z.val‖ = 1 → χ (v.place.postU z) = 1) :
    v.eK.Within {y | χ (det y) = 1} :=
  v.eK_avg.within.mono (by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, Place.det_postG]
    exact h _ (Spot.mem_ballG.mp hx).2.2.2.2)

private lemma withinT {p} (v : Spot K (some p))
    (h : ∀ z : v.Fˣ, ‖z.val‖ = 1 → χ (v.place.postU z) = 1) :
    v.T.Within {y | χ (det y) = χ v.P} :=
  ((((withinBall χ v h).mul (within_point _)).mul (withinBall χ v h)).smul _).mono (by
    rintro _ ⟨_, ⟨x, hx, _, rfl, rfl⟩, y, hy, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy])

lemma bend_occurs (occ : Occurs S ω t)
    (cc : Continuous χ)
    (d : ℕ) (pos : 0 < d) (power : χ ^ d = 1)
    (principal : ∀ a, χ (Ade.diagU a) = 1)
    (unit : ∀ p ∈ S, ∀ v : Spot K (some p), ∀ z : v.Fˣ, ‖z.val‖ = 1 →
      χ (v.place.postU z) = 1) :
    Occurs S (ω * χ ^ 2) (fun p (v : Spot K (some p)) => χ v.P * t p v) := by
  obtain ⟨f, hf, nf⟩ := occ
  have cf := hf.continuous
  have modulus (z) : ‖χ z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one pos.ne').mp
    rw [← norm_pow, ← MonoidHom.pow_apply, power, MonoidHom.one_apply, norm_one, one_pow]
  refine ⟨fun y => χ (det y) * f y, ?_, ?_⟩
  case refine_2 =>
    obtain ⟨x, hx⟩ := Function.ne_iff.mp nf
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero (Group.isUnit _ |>.map χ).ne_zero hx⟩
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [norm_mul, modulus] using hf.bounded
  · intro g x; rw [map_mul, det_map, map_mul, hf.rational]
    exact congrArg (· * f x) ((congrArg (· * _) (principal (det g))).trans (one_mul _))
  · intro z x
    rw [map_mul, det_scalar, map_mul, map_pow, hf.center, MonoidHom.mul_apply, MonoidHom.pow_apply]
    ac_rfl
  · intro v h; funext x
    rw [bend χ cf cc (c:=1), mul_one, hf.knob]
    refine (h.within_power_ade v d pos.ne').mono ?_
    rintro y ⟨z, e⟩
    simp only [Set.mem_ofPred_eq, ← e, map_pow, ← MonoidHom.pow_apply, power, MonoidHom.one_apply]
  · intro p hp v; funext x
    rw [bend χ cf cc (withinBall _ _ (unit p hp _)), mul_one, hf.sph p hp]
  · intro p hp v; funext x
    rw [bend χ cf cc (withinT _ _ (unit p hp _)), hf.tone p hp]
    simp only [Pi.smul_apply, smul_eq_mul]
    ac_rfl
  · intro g
    simp only [map_mul, det_upper, one_mul]
    rw [eval_left _ _ (by fun_prop), hf.cusp, mul_zero]
