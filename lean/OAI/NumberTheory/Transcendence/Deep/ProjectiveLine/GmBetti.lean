module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
public import OAI.NumberTheory.Transcendence.Geo.Betti.Turn

/-! # Betti cohomology in degree one on `Gm`

We fix the positive loop, going once around zero counterclockwise,
and the resulting cohomology evaluation isomorphism with arbitrary
coefficients.
-/

@[expose] public section
noncomputable section

open scoped unitInterval
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.Gm

variable {R : Type} [CommRing R] {s : (Sp R).pt ℂ}

local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

/-- Base point, with coordinate one. -/
def onePt (s : (Sp R).pt ℂ) : (Gm R).pt s :=
  (ptEquiv s).symm 1

@[simp] lemma ptEquiv_onePt (s : (Sp R).pt ℂ) : ptEquiv s (onePt s) = 1 :=
  (ptEquiv s).apply_symm_apply _

/-- The standard positive loop. -/
def loop (s : (Sp R).pt ℂ) : Path (onePt s) (onePt s) :=
  genLoop.map (anHomeomorph s).symm.continuous

@[simp] lemma ptEquiv_loop (s : (Sp R).pt ℂ) (t : I) :
    ptEquiv s (loop s t) = genLoop t :=
  (ptEquiv s).apply_symm_apply _

lemma evalUnit_loop (s : (Sp R).pt ℂ) (t : I) :
    (loop s t).val.evalUnit (coord R) = genLoop t :=
  ptEquiv_loop s t

lemma evalΓ_loop (s : (Sp R).pt ℂ) (t : I) :
    (loop s t).val.evalΓ (coord R) = Complex.exp (τ * (t : ℝ)) := by
  rw [← Scheme.pt.val_evalUnit, evalUnit_loop, genLoop_apply, coe_cexp]

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma loopValue_eq (a : cohom A ((Gm R).pt s) 1) :
    loopValue (loop s) a =
      loopValue genLoop ((pull A (anHomeomorph s).symm).H 1 a) := by
  rw [loopValue_pull]
  rfl

lemma loopValue_bijective (s : (Sp R).pt ℂ) :
    Function.Bijective (loopValue (A := A) (loop s)) := by
  have e : (loopValue (A := A) (loop s) : _ → A) =
      loopValue genLoop ∘ ((pull A (anHomeomorph s).symm).H 1) :=
    funext loopValue_eq
  rw [e]
  let g : C(ℂˣ, (Gm R).pt s) := (anHomeomorph s).symm
  have hg : IsHomeomorph g := (anHomeomorph s).symm.isHomeomorph
  have h := pull_qiso_of_homeo (A := A) g hg 1
  exact (loopValue_genLoop_bijective (A := A)).comp h

/-- Cohomology evaluation on the positive loop. -/
def bettiEquiv (s : (Sp R).pt ℂ) :
    cohom A ((Gm R).pt s) 1 ≃+ A :=
  AddEquiv.ofBijective (loopValue _) (loopValue_bijective s)

lemma bettiEquiv_apply (a : cohom A ((Gm R).pt s) 1) :
    bettiEquiv s a = loopValue (loop s) a := rfl

lemma bettiEquiv_pull_anHomeomorph (s : (Sp R).pt ℂ) (b : cohom A ℂˣ 1) :
    bettiEquiv s ((pull A (anHomeomorph s)).H 1 b) = loopValue genLoop b := by
  rw [bettiEquiv_apply, loopValue_pull]
  refine DFunLike.congr_fun (loopValue_congr fun t => ?_) b
  exact ptEquiv_loop s t

lemma bettiEquiv_symm_apply (s : (Sp R).pt ℂ) (a : A) :
    (bettiEquiv s).symm a =
      (pull A (anHomeomorph s)).H 1 (windClass a) := by
  apply (bettiEquiv s).injective
  rw [AddEquiv.apply_symm_apply, bettiEquiv_pull_anHomeomorph, genLoop_windClass]

lemma loopValue_wind {x : (Gm R).pt s} (p : Path x x)
    (a : cohom A ((Gm R).pt s) 1) :
    loopValue p a = wind (p.map (anHomeomorph s).continuous) • bettiEquiv s a := by
  obtain ⟨b, rfl⟩ := (bettiEquiv s).symm.surjective a
  rw [AddEquiv.apply_symm_apply, bettiEquiv_symm_apply,
    loopValue_pull, loopValue_windClass]

@[simp] lemma bettiEquiv_post (g : A →+ B) (a : cohom A ((Gm R).pt s) 1) :
    bettiEquiv s ((post _ g).H 1 a) = g (bettiEquiv s a) :=
  loopValue_post ..

@[simp] lemma bettiEquiv_smul {L : Type} [Ring L] [Module L A] (c : L)
    (a : cohom A ((Gm R).pt s) 1) :
    bettiEquiv s (c • a) = c • bettiEquiv s a :=
  loopValue_smul ..

variable {S : Type} [CommRing S] {t : (Sp S).pt ℂ}

lemma bettiEquiv_pull_of_coord (f : C((Gm R).pt s, (Gm S).pt t))
    (h : ∀ x, ptEquiv t (f x) = ptEquiv s x)
    (b : cohom A ((Gm S).pt t) 1) :
    bettiEquiv s ((pull A f).H 1 b) = bettiEquiv t b := by
  rw [bettiEquiv_apply, loopValue_pull, bettiEquiv_apply]
  refine DFunLike.congr_fun (loopValue_congr fun r => ?_) b
  change f (loop s r) = loop t r
  apply (ptEquiv t).injective
  rw [h, ptEquiv_loop, ptEquiv_loop]

/-- Lift the positive loop along a power map. The endpoint has coordinate
`exp (2πi/n)`. -/
lemma exists_lift_loop (f : (Gm R).pt s → (Gm R).pt s)
    (n : ℕ) (hn : n ≠ 0)
    (hf : ∀ x, ptEquiv s (f x) = ptEquiv s x ^ n)
    (y : (Gm R).pt s)
    (hy : (ptEquiv s y : ℂ) = Complex.exp (τ / n)) :
    ∃ p : Path (onePt s) y, ∀ r, f (p r) = loop s r := by
  let p := ofLog 1 (ptEquiv s y) (τ / n) (by rw [Units.val_one, div_one, hy])
  let q := p.map (anHomeomorph s).symm.continuous
  refine ⟨q.cast rfl ((ptEquiv s).symm_apply_apply y).symm, fun r => (ptEquiv s).injective ?_⟩
  change ptEquiv s (f ((ptEquiv s).symm (p r))) = _
  rw [hf, Equiv.apply_symm_apply, ptEquiv_loop, genLoop_apply]
  dsimp only [p]
  rw [ofLog_apply, one_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_cexp, coe_cexp, ← Complex.exp_nat_mul,
    ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

end AlgebraicGeometry.Gm
