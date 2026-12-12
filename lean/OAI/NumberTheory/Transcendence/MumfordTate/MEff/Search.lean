module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.WeakEnum
public import OAI.NumberTheory.Transcendence.Eff.TensorESA
import OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Finding witnesses for measurement

We want a certificate with rational matrices allowing extraction of
a target étale action from the measured one up to Tate twist.
This is asserted simultaneously for *all gauges*. Thus:

* existence by compression (sandwich lemma for gauge systems);
* a semidecision problem in universal gauge laws.

We do not have to test properties of actual Galois images at this step.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M Betti Groups

local notation "s" => algebraMap ℚ ℂ

/-- Measurement extraction on gauge systems. -/
def MeasCert {n : Type} [DecidableEq n] [Fintype n]
    (Y : GSys s n) (S : Setup) (d : ℕ) (A : Matrix n S.T ℚ) (B : Matrix S.T n ℚ) : Prop :=
  ∀ g, (Y.T g).val = ((GSys.tate s).T g).val () () ^ d •
    (A.map s * tblock (S.universal.T g).val * B.map s)

lemma exists_cert (h : PreExistence) [StiffGeometry] (p : Nat.Primes)
    {n : Type} [DecidableEq n] [Fintype n] {Y : GSys s n} (hY : IsNori s Y) :
    ∃ S : Setup, S.Weak p ∧ ∃ d A B, MeasCert Y S d A B := by
  obtain ⟨d, S, hS, hsub⟩ := (h p Y.dual (.dual hY)).exists
  have hcopy := (hsub.dual.tateTwist (GSys.tate s) d)
  rw [RSys.dual_tateTwist, RSys.dual_dual, ← RSys.tateTwist_add] at hcopy
  rw [neg_add_cancel, RSys.tateTwist_zero] at hcopy
  obtain ⟨A, B, hAB⟩ := hcopy.exists_sandwich_T
  refine ⟨S, hS.toWeak, d, A, B, fun g => ?_⟩
  rw [hAB, RSys.tateTwist, RSys.lineTwist_T, RSys.linePow_T, zpow_natCast, map_pow,
    gl_smul_val, Units.val_pow_eq_pow_val, gl1_val, Matrix.mul_smul, Matrix.smul_mul,
    RSys.dual_T, hS.stable.tblock_eq]

/-- The desired gauge system from a cell and tensor expression. -/
def readTarget (v : DGaugeVertex s) (e : TensorExpr) :
    GSys s (e.idx (v.n ⊕ Unit)) :=
  ((v.X.gsys s v.i v.b).sum (GSys.lefschetz s)).eval e

lemma readTarget_nori (v : DGaugeVertex s) (e : TensorExpr) :
    IsNori s (readTarget v e) :=
  (tensorClosed_isNori s).eval (.sum (Cell.isNori_gsys ..) (GSys.isNori_lefschetz s)) e

lemma readTarget_T (v : DGaugeVertex s) (e : TensorExpr) (g) :
    (readTarget v e).T g = e.eval (glSum (v.gl g, (GSys.lefschetz s).T g)) := rfl

abbrev MeasHit [StiffGeometry] (p : Nat.Primes)
    (n : Type) :=
  Σ d : {d : DSetup // d.obj.Weak p},
    ℕ × Matrix n d.val.obj.T ℚ × Matrix d.val.obj.T n ℚ

class MeasSearch : Prop where
  can [StiffGeometry] : Can (
    INPUT (p : Nat.Primes) (v : DGaugeVertex s) (e : TensorExpr),
      FIND m : MeasHit p (e.idx (v.n ⊕ Unit)),
        MeasCert (readTarget v e) m.1.val.obj m.2.1 m.2.2.1 m.2.2.2)

variable [GaugeTwo] [StageEff] [ESABase]

@[local effect] private lemma semi_cert :
    Can (INPUT (v : DGaugeVertex s) (e : TensorExpr),
      ESETUP S, INPUT d A B, semi (MeasCert (readTarget v e) S d A B)) := by
  eff_intro' v e S d A B
  eff_apply GaugeTwo.can ℚ s v (setupVertex S) (fun x =>
    (e.eval (glSum (x.1, x.2.2))).val = (glDual x.2.2).val () () ^ d •
      (A.map s * tblock x.2.1.val * B.map s))
  all_goals esa_eff

theorem MeasSearch.assemblyStep [WeakEnum] (h : PreExistence) : MeasSearch where
  can := by
    intro _
    eff_intro p v e
    eff_search
    · obtain ⟨S, hS, d, A, B, cert⟩ := exists_cert h p (readTarget_nori v e)
      obtain ⟨_⟩ := StageEff.display S.toStage
      exact ⟨⟨⟨⟨S⟩,hS⟩,d,A,B⟩,cert⟩
    · eff [WeakEnum.enum]
    · eff

end OAI.NumberTheory.Transcendence.Effective
