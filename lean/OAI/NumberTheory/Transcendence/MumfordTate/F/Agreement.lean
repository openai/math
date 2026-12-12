module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Descending charpoly agreement, including untwisting
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix Groups Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} {n : Type} [Fintype n] [DecidableEq n]

/-- Intermediate output of the measured subquotient case. -/
@[expose] public def Agrees (φ : Phi) (X : Sys K n) : Prop :=
  ∀ C : Matrix n n ℂ, X.IsHom X C →
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K ι σ →
    ∀ τ : GalC, ((X.cr φ p ι).val * X.dR X C).charpoly =
      ((X.rho ℓ σ).val * C).charpoly.map τ.toRingHom

private lemma cancel_charpoly {A B : Matrix n n ℂ} {a : ℂ} (ha : a ≠ 0)
    (h : (a • A).charpoly = (a • B).charpoly) : A.charpoly = B.charpoly := by
  rw [SpecCycle.matrix_charpoly_eq_iff_trace_pow] at h ⊢
  intro i
  specialize h i
  rw [smul_pow, trace_smul, smul_pow, trace_smul] at h
  exact mul_left_cancel₀ (pow_ne_zero i ha) h

private lemma untwist_aux {A B : Matrix n n ℂ} {x y : GL Unit ℂ} (τ : GalC)
    (hT : x.val.charpoly = y.val.charpoly.map τ.toRingHom)
    (h : ((gl1 x).val • A).charpoly = ((gl1 y).val • B).charpoly.map τ.toRingHom) :
    A.charpoly = B.charpoly.map τ.toRingHom := by
  rw [← charpoly_map] at hT h ⊢
  have ht : (gl1 x).val = τ.toRingHom (gl1 y).val := by
    rw [gl1_val, gl1_val]
    simpa [trace] using (SpecCycle.matrix_charpoly_eq_iff_trace_pow _ _).mp hT 1
  rw [Matrix.map_smulₛₗ _ τ.toRingHom _ (fun _ => _root_.map_mul ..), ← ht] at h
  exact cancel_charpoly (Units.ne_zero _) h

variable {φ : Phi} {X : Sys K n}

public lemma Agrees.untwist {t : Sys K Unit} (h : Agrees φ (X.lineTwist t)) (ht : Agrees φ t) :
    Agrees φ X := by
  intro C hc
  filter_upwards [h C (hc.lineTwist t), ht 1 t.isHom_id] with p h1 h2 ι ℓ hℓ σ hσ τ
  specialize h1 ι ℓ hℓ σ hσ τ
  specialize h2 ι ℓ hℓ σ hσ τ
  rw [t.dR_one, mul_one, mul_one] at h2
  rw [X.lineTwist_cr, X.lineTwist_dR, X.lineTwist_rho, gl_smul_val, gl_smul_val,
    smul_mul_assoc, smul_mul_assoc] at h1
  exact untwist_aux τ h2 h1

private lemma desc {a b : Polynomial ℂ} (h : ∀ τ : GalC, a = b.map τ.toRingHom) :
    ∃ f : Polynomial ℚ, f.map (algebraMap ℚ ℂ) = a := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro j
  have ab := (h 1).trans Polynomial.map_id
  refine isRationalPoint_iff.mp fun τ _ => ?_
  change τ.toRingHom (a.coeff j) = a.coeff j
  rw [← Polynomial.coeff_map, ab, ← h, ab]

public lemma Agrees.traceAgreement (h : Agrees φ X)
    (hex : ∀ p : Nat.Primes, ∀ ι : qbar →+* PadicAlgCl p, ∃ σ, IsGeoFrobK K ι σ) :
    X.TraceAgreement φ := by
  intro C hc
  refine (h C hc).mono fun p hp ι => ?_
  obtain ⟨σ,hσ⟩ := hex p ι
  obtain ⟨ℓ,hℓ⟩ := exists_ne p
  obtain ⟨f,hf⟩ := desc (hp ι ℓ hℓ σ hσ)
  exact ⟨f,hf.symm,fun m hm τ hτ =>
    ((hf.trans (hp ι m hm τ hτ 1)).trans Polynomial.map_id).symm⟩

end OAI.NumberTheory.Transcendence.MumfordTate.F
