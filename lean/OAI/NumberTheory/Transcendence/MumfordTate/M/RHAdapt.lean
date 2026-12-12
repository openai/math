module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Probe
public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHFlag
import OAI.NumberTheory.Transcendence.MumfordTate.M.Core

/-!
# Existence of adapted frame

The Riemann–Hilbert part of the argument for measurements
(paper 1, section M). See `Probe.exists_adapted`.

Given the period matrix with log differential equation, assumptions:
* canonical residues in affine chart;
* regular singular also at infinity (after gauge change);
* pure Betti conditions from `Probe.Valid`;
* jump gauge condition at basepoint.

Conclusion: there is an adapted basis after gauge change over ℚ[X].
-/

@[expose] public section
noncomputable section

open Polynomial Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open RH Curves Groups

variable {B : L.Base}

namespace Periods

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Regard periods as a function on routes. -/
abbrev along (A : Periods B n) (r : Route B) := A r.path

/-- Polynomial gauge change of periods. -/
def gauge (A : Periods B n) (G : GL n ℚ[X]) : Periods B n where
  toFun p := regauge G A.along ⟨_,p⟩

lemma gauge_apply (A : Periods B n) (G : GL n ℚ[X])
    {x : B.plane} (p : πpath B.anchor x) :
    A.gauge G p = GeneralLinearGroup.map (evQ x) G * A p := rfl

end Periods

variable {U F T : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]
variable {M : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) ℚ[X]} {P : Probe B U F T}

namespace RH

variable {A : Route B → GL (U ⊕ F ⊕ T) ℂ} {S : Subalgebra ℚ (Route B → ℂ)}

lemma Flagged.trivialize (h : Flagged A) (k : Model S M A)
    (hm : ∀ r s : Route B, r.z = s.z → tblock (monoAt A r s).val = 1) :
    ∃ (G : GL (U ⊕ F ⊕ T) ℚ[X]) (C : GL T ℂ), Flagged (regauge G A) ∧
      ∀ r, tblock (regauge G A r).val = C.val := by
  have hs : Single h.tMat := fun r s e => inv_mul_eq_one.mp
    (Units.ext ((h.tMono r s).trans (hm r s e)))
  obtain ⟨g,hg⟩ := (h.tModel k).trivialize hs
  let G : GL (U ⊕ F ⊕ T) ℚ[X] := glSum (1, glSum (1, g))
  have hG : IsFlag G.val := ⟨rfl, rfl⟩
  refine ⟨G, h.tMat .base, fun r => (hG.gl_map _).gl_mul (h r), fun r => ?_⟩
  rw [regauge, Units.val_mul, (hG.gl_map _).tblock_mul (h r)]
  exact congrArg Units.val (hg r)

lemma Flagged.pair (h : Flagged A) (k : Model S M A) {τ : ℂ} (hτ : τ ≠ 0)
    (hm : ∀ r s : Route B, r.z = s.z →
      IsGood (monoAt A r s).val P.bC.val P.bC.val 1 1)
    (hj : ∀ σ, ∃ t, IsGood (jump A σ).val P.bC.val P.bC.val (τ⁻¹ * σ τ) t)
    {C : GL T ℂ} (hc : ∀ r, tblock (A r).val = C.val) :
    ∃ Q : Matrix F F ℚ[X],
      (∀ r, IsGood (A r).val P.bC.val (Q.map r.ev) τ C.val) ∧
      IsUnit (Q.map (algebraMap ℚ[X] B.line.R)) := by
  have hu : IsUnit (τ • P.bC.val) := P.bC.isUnit.smul (Units.mk0 τ hτ)
  obtain ⟨Q,hQ,hQ'⟩ := (h.fModel k).pair hu
    (fun r s e => by
      rw [pull, h.fMono, Matrix.mul_smul, Matrix.smul_mul, (hm r s e).pair, one_smul])
    (fun σ => by
      obtain ⟨_, he⟩ := hj σ
      have b : P.bC.val.map (σ : ℂ →+* ℂ) = P.bC.val :=
        Matrix.ext fun i j => DFunLike.congr_fun
          (Subsingleton.elim ((σ : ℂ →+* ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ))
          (P.b.val i j)
      rw [pull, h.fJump, Matrix.mul_smul, Matrix.smul_mul, he.pair, ← mul_smul,
        mul_inv_cancel_left₀ hτ, Matrix.map_smul' _ _ _ (map_mul _), b]; rfl)
  exact ⟨Q, fun r => ⟨h r, hQ r, hc r⟩, hQ'⟩

end RH

namespace Probe

variable {A : Periods B (U ⊕ F ⊕ T)}

open Path.Homotopic.Quotient in
lemma IsPeriod.monoAt (h : P.IsPeriod A) (r s : Route B) (e : r.z = s.z) :
    ∃ p, monoAt A.along r s = P.monC p := by
  obtain ⟨x,γ⟩ := r
  obtain ⟨y,δ⟩ := s
  obtain rfl : x = y := Subtype.ext e
  refine ⟨δ.trans γ.symm, ?_⟩
  change (A γ)⁻¹ * A δ = _
  rw [inv_mul_eq_iff_eq_mul, ← h.mon, trans_assoc, symm_trans, trans_refl]

/-- Existence of adapted polynomial frame, from monodromy and jump compatibility. -/
theorem exists_adapted (hv : P.Valid) (ha : P.IsPeriod A)
    (h : Solution M A.along) (hI : RegInfinity A.along) (hc : Canonical B M)
    {τ : ℂ} (hτ : τ ≠ 0)
    (hj : ∀ σ, ∃ t, IsGood (jump A.along σ).val P.bC.val P.bC.val (τ⁻¹ * σ τ) t) :
    ∃ G : GL (U ⊕ F ⊕ T) ℚ[X], Nonempty (P.Adapted (A.gauge G) τ) := by
  obtain ⟨S,pv,k⟩ := exists_pv h hI
  have model : Model S M A.along := ⟨k, pv, hc, h⟩
  obtain ⟨H,hH⟩ := find_flag pv k
    (fun r s e => by
      obtain ⟨p,ep⟩ := ha.monoAt r s e
      exact ⟨P.mon p, hv.flag p, ep.symm⟩)
    (fun σ => by obtain ⟨_,g⟩ := hj σ; exact g.flag)
  have hm (G : GL (U ⊕ F ⊕ T) ℚ[X]) (r s : Route B) (e : r.z = s.z) :
      IsGood (monoAt (regauge G A.along) r s).val P.bC.val P.bC.val 1 1 := by
    obtain ⟨p,ep⟩ := ha.monoAt r s e
    rw [monoAt_regauge _ _ e, ep]
    exact hv.goodC p
  obtain ⟨g,C,hg,hC⟩ := Flagged.trivialize hH (model.transform H)
    (fun r s e => (hm H r s e).t_eq)
  rw [← regauge_mul] at hg hC
  obtain ⟨Q,hQ,hQ'⟩ := hg.pair (model.transform (g * H)) hτ (hm _)
    (fun σ => by rw [jump_regauge]; exact hj σ) hC
  exact ⟨g * H, ⟨⟨C, Q, fun γ => hQ ⟨_,γ⟩, hQ'⟩⟩⟩

end Probe

end OAI.NumberTheory.Transcendence.MumfordTate.M
