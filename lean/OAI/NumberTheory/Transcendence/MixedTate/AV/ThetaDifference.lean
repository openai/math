module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaOps
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineMult

/-!
# Difference frame

In the second variable our frame is periodic. In the first
variable, it is holomorphic and transforms according to the
alternating form.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Theta
open Analytic

variable {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line} (T : A.Theta s L)

def bracket (z w : A.Lie s) : ℂ := T.H z w - T.H w z

lemma bracket_add (z w v : A.Lie s) :
    T.bracket z (w+v) = T.bracket z w + T.bracket z v := by
  simp [bracket]; ring

lemma bracket_nsmul (n : ℕ) (z w : A.Lie s) :
    T.bracket z (n • w) = n * T.bracket z w := by
  simp [bracket,nsmul_eq_mul,mul_sub]

lemma nsmul_bracket (n : ℕ) (z w : A.Lie s) :
    T.bracket (n • z) w = n * T.bracket z w := by
  simp [bracket,nsmul_eq_mul,mul_sub]

lemma logU_bracket (z w : A.Lie s) :
    logU (expU (T.bracket z w)) = 0 := by
  rw [bracket,logU_expU, ← T.symm w]; simp

def diff (z w : A.Lie s) : ℂˣ :=
  T.p (z+w) / (T.p z * T.p w) / expU (T.H w z)

@[simp] lemma diff_zero (z : A.Lie s) : T.diff z 0 = 1 := by simp [diff,T.zero]
@[simp] lemma zero_diff (z : A.Lie s) : T.diff 0 z = 1 := by simp [diff,T.zero]

lemma diff_ratio (z w : A.Lie s) :
    T.diff z w / T.diff w z = expU (T.bracket z w) := by
  rw [diff,diff,mul_comm (T.p z),add_comm,bracket,expU_sub]
  simp

lemma diff_periodic (z w : A.Lie s) {v} (hv : v ∈ A.lattice s) :
    T.diff z (w+v) = T.diff z w := by
  rw [diff,diff,← add_assoc,T.shift _ _ hv,T.shift _ _ hv,map_add,map_add,
    LinearMap.add_apply,expU_add,expU_add]
  apply Units.ext
  simp only [Units.val_mul,Units.val_div_eq_div_val]
  field_simp

lemma diff_shift (z w : A.Lie s) {v} (hv : v ∈ A.lattice s) :
    T.diff (z+v) w = T.diff z w * expU (T.bracket v w) := by
  rw [div_eq_iff_eq_mul.mp (T.diff_ratio (z+v) w),
    div_eq_iff_eq_mul.mp (T.diff_ratio z w),T.diff_periodic _ _ hv]
  have e : T.bracket (z+v) w = T.bracket z w + T.bracket v w := by
    simp [bracket]; ring
  rw [e,expU_add]
  ac_rfl

variable [ExpTheory]

lemma diff_hol (w z : A.Lie s) :
    LineHol (A.alg.prod A.alg) (lineDefect A L)
      (fun z => A.duo (A.exp s z) (A.exp s w)) (fun z => T.diff z w) z := by
  have hy : HolAt (fun z => A.duo (A.exp s z) (A.exp s w)) z :=
    SFT.regAt_pairPt (hol_expAlg z) regAt_const
  refine LineHol.div_fun (LineHol.div (LineHol.pull _ ?_ hy)
    (LineHol.mul (LineHol.pull _ ?_ hy) (LineHol.pull _ ?_ hy)))
    ((hol_expU _).comp (regAt_clm (T.H w).toContinuousLinearMap))
  · simpa [expAlg,duo] using
      (T.hol (z+w)).comp (f := fun z => z+w) (regAt_id.add regAt_const)
  · simpa [duo] using! T.hol z
  · simp only [duo,SFT.snd_pairPt]; exact LineHol.const _ _


/-- Theta frame on a discrepancy line (flat). -/
def flat {a : A.ratPt} {w : A.Lie s} (e : A.exp s w = A.ratMap s a) :
    A.Theta s (A.discrepancy L a) where
  H := 0
  symm := by simp
  p z := T.diff z w
  zero := T.zero_diff _
  hol z := by
    have hg : LineHol A.alg ((A.ratTranslation a).hom.lineMap L)
        (A.expAlg s) (fun z => T.p (z+w)) z := by
      apply LineHol.pull _ _ (hol_expAlg z)
      have eq (z) : (A.ratTranslation a).pt (A.expAlg s z) = A.expAlg s (z+w) :=
        Subtype.ext (by
          unfold expAlg
          rw [map_add,e]; exact pt_ratTranslation ..)
      simp only [eq]
      exact (T.hol (z+w)).comp (f := fun z => z+w) (regAt_id.add regAt_const)
    simpa only [diff,div_mul_eq_div_div] using!
      ((hg.div (T.hol z)).div_fun (b := fun _ => T.p w) regAt_const).div_fun
        ((hol_expU _).comp (regAt_clm (T.H w).toContinuousLinearMap))
  shift z v hv := by
    simpa [T.diff_shift _ _ hv] using congrArg (T.diff z w * ·)
      (show expU (T.bracket v w) = T.diff v w by
        simpa using (T.diff_shift 0 w hv).symm)
  abs v hv := by
    have e := T.diff_shift 0 w hv
    simp at e
    simp [e,T.logU_bracket]

@[simp] lemma flat_H {a : A.ratPt} {w : A.Lie s} (e : A.exp s w = A.ratMap s a) :
    (T.flat e).H = 0 := rfl

@[simp] lemma flat_p {a : A.ratPt} {w : A.Lie s} (e : A.exp s w = A.ratMap s a) (z) :
    (T.flat e).p z = T.diff z w := rfl

omit [ExpTheory] in
lemma diff_of_period (v w : A.Lie s) (hv : v ∈ A.lattice s) :
    T.diff v w = expU (T.bracket v w) := by simpa using T.diff_shift 0 w hv

end OAI.NumberTheory.Transcendence.AGp.Theta
