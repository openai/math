module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Halcyon
open Polynomial IsLocalRing

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable {g : ℚ[X][X]}

/-- Specialize inner variable. -/
def sail (g : ℚ[X][X]) (t : R) : R[X] := g.map ((aeval t).toRingHom)

lemma sail_map (f : R →+* S) (t : R) :
    (sail g t).map f = sail g (f t) := by
  unfold sail
  rw [map_map]
  congr 1
  ext1
  · exact Subsingleton.elim ..
  · simp

lemma follow (g : ℚ[X][X]) (f : R →+* S) (t y : R) :
    f ((sail g t).eval y) = (sail g (f t)).eval (f y) := by
  rw [← sail_map, eval_map_apply]

lemma jet (g : ℚ[X][X]) (f : R →+* S) (t y : R) :
    f ((derivative (sail g t)).eval y) =
      (derivative (sail g (f t))).eval (f y) := by
  rw [← sail_map, derivative_map, eval_map_apply]

structure Forecast (g : ℚ[X][X]) : Prop where
  monic : g.Monic
  simple : ∀ {k : Type} [Field k] [Algebra ℚ k] (z : k),
    (sail g 0).eval z = 0 → (derivative (sail g 0)).eval z ≠ 0
  obstruct : ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (p : K[X]),
    (sail g X).eval p ≠ 0

lemma splice (n : ℕ) {t y : R}
    (root : (sail g t).eval y = 0)
    (unit : IsUnit ((derivative (sail g t)).eval y)) :
    ∃ p : R[X], p.eval t = y ∧
      (X - C t)^n ∣ (sail g X).eval p := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp unit
  induction n with
  | zero => exact ⟨C y, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,dv⟩ := ih
    let e := (sail g X).eval p
    have he : e.eval t = 0 := by
      simpa [hp, root] using follow g (evalRingHom t) X p

    let h := (derivative (sail g X)).eval p
    have hh : h.eval t * z = 1 := by
      have : h.eval t = (derivative (sail g t)).eval y := by
        simpa [hp] using jet g (evalRingHom t) X p
      rwa [this]
    refine ⟨p + (-(C z * e)), by simp [he,hp], ?_⟩
    obtain ⟨b,hb⟩ := (sail g X).exists_mul_sq_add_linear_part_eq_eval_add p (-(C z * e))
    rw [← hb]
    have :
        b * (-(C z * e))^2 + h * (-(C z * e)) + e =
        e * (b * C z^2 * e - h * C z + 1) := by ring
    rw [this, pow_succ]
    refine mul_dvd_mul dv (dvd_iff_isRoot.mpr ?_)
    simp [IsRoot, he, hh]

variable [IsLocalRing R]

omit [Algebra ℚ R] in
lemma near {f : R[X]} {y z : R}
    (h : f.eval y = 0) (u : residue R ((derivative f).eval y) ≠ 0)
    (hz : residue R z = residue R y) : f.eval z ∣ z - y := by
  obtain ⟨b,hb⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (z-y)
  rw [h, add_sub_cancel] at hb
  rw [show f.eval z = (b*(z-y) + (derivative f).eval y) * (z-y) by rw [←hb]; ring]
  have hunit : IsUnit (b*(z-y) + (derivative f).eval y) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa [hz] using u
  simpa using mul_dvd_mul (hunit.dvd : _ ∣ (1:R)) (dvd_refl (z-y))

lemma cable (h : Forecast g) {τ : R} (small : residue R τ = 0) (n : ℕ) :
    ∃ s : Finset R[X], ∀ t y : R, τ ∣ t → (sail g t).eval y = 0 →
      ∃ p ∈ s, τ^n ∣ p.eval t - y := by
  classical
  let f : (ResidueField R)[X] := sail g 0

  have vanish {t : R} (d : τ ∣ t) : residue R t = 0 := by
    simpa [small] using map_dvd (residue R) d
  have root {t y : R} (d : τ ∣ t) (e : (sail g t).eval y = 0) :
      f.IsRoot (residue R y) := by
    simpa [IsRoot,f,vanish d,e] using
      (follow g (residue R) t y).symm
  have u {t y : R} (d : τ ∣ t) (e : (sail g t).eval y = 0) :
      residue R ((derivative (sail g t)).eval y) ≠ 0 := by
    rw [jet, vanish d]
    exact h.simple _ (root d e)
  have claim (z : ResidueField R) :
      ∃ p : R[X], ∀ t y : R, τ ∣ t → (sail g t).eval y = 0 → residue R y = z →
        τ^n ∣ p.eval t - y := by
    by_cases l : ∃ t y : R, τ ∣ t ∧ (sail g t).eval y = 0 ∧ residue R y = z
    swap
    · exact ⟨0, fun t y d e he => (l ⟨t,y,d,e,he⟩).elim⟩
    obtain ⟨t₀,y₀,d₀,e₀,r₀⟩ := l
    obtain ⟨p,hp,dv⟩ := splice n e₀ ((residue_ne_zero_iff_isUnit _).mp (u d₀ e₀))
    refine ⟨p, fun t y d e r => ?_⟩

    have hz : residue R (p.eval t) = residue R y := by
      rw [r,←r₀,←hp,←eval_map_apply,←eval_map_apply,vanish d,vanish d₀]
    refine dvd_trans (pow_dvd_pow_of_dvd (dvd_sub d d₀) _) (dvd_trans ?_ (near e (u d e) hz))
    have l := map_dvd (evalRingHom t) dv
    rw [follow] at l
    simpa using l
  choose p hp using claim
  refine ⟨f.roots.toFinset.image p, fun t y d e => ⟨_,Finset.mem_image_of_mem _ ?_,hp _ t y d e rfl⟩⟩
  have ne : f ≠ 0 := (show f.Monic from h.monic.map _).ne_zero
  simpa [mem_roots ne] using root d e

open Filter

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] [IsLocalRing R] [Algebra ℚ R] in
lemma clip (L : R →+ K) (τ : R) {t : K} (ne : t ≠ 0) (p : R[X]) :
    ∃ q : K[X], ∀ j : ℕ, L (p.eval (τ*j)) = q.eval (t*j) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b, by simp [ha,hb]⟩
  | monomial n a =>
    refine ⟨C (L (a*τ^n)) * (C t⁻¹ * X)^n, fun j => ?_⟩
    rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_X, inv_mul_cancel_left₀ ne]
    rw [eval_monomial,mul_pow, ←mul_assoc, mul_comm _ ((j:R)^n), mul_comm _ ((j:K)^n)]
    simpa using map_nsmul L (j^n) (a*τ^n)

lemma reef (h : Forecast g) (p : K[X]) :
    ∀ᶠ t in cofinite, (sail g t).eval (p.eval t) ≠ 0 := by
  have hn : (sail g X).eval p ≠ 0 := by
    intro bad
    have e := follow g (mapRingHom (algebraMap K (AlgebraicClosure K))) X p
    rw [bad,map_zero,coe_mapRingHom,map_X] at e
    exact h.obstruct _ e.symm
  refine (Polynomial.finite_setOfPred_isRoot hn).eventually_cofinite_notMem.mono ?_
  intro t nt e
  apply nt
  change eval t ((sail g X).eval p) = 0
  simpa [e] using follow g (evalRingHom t) X p

lemma cast_off (h : Forecast g) (i : R →+* K)
    {τ : R} (small : residue R τ = 0) (ne : i τ ≠ 0)
    (L : R →+ K) (n : ℕ) (kill : ∀ y, τ^n ∣ y → L y = 0) :
    ∀ᶠ j : ℕ in cofinite, ∀ y, L y = i y → (sail g (τ*j)).eval y ≠ 0 := by
  obtain ⟨s,hs⟩ := cable h small n
  have inj : Function.Injective (fun j : ℕ => i τ * j) :=
    fun _ _ e => Nat.cast_injective (mul_left_cancel₀ ne e)
  have ev : ∀ᶠ j : ℕ in cofinite, ∀ p ∈ s,
      (sail g (i τ * j)).eval (L (p.eval (τ*j))) ≠ 0 := by
    rw [eventually_all_finset]
    intro p _
    obtain ⟨q,hq⟩ := clip L τ ne p
    simpa only [hq] using inj.tendsto_cofinite.eventually (reef h q)

  refine ev.mono (fun j hj y hy e => ?_)
  obtain ⟨p,hp,w⟩ := hs _ _ (dvd_mul_right ..) e
  apply hj p hp
  have l := kill _ w
  rw [map_sub,hy,sub_eq_zero] at l
  rw [l]
  simpa [e] using (follow g i (τ*j) y).symm
