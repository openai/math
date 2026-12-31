module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Retrieve
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Rebase
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-! # Information recovered by the period detector -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Matrix Period MGL
open scoped Matrix.Norms.Operator

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool} (X Y : l.Plate a s)

def discord (d : S.Dial) (g : MGL S.n F) := (Y.adjusted d)⁻¹ * rat g * X.adjusted d

lemma log_discord (d g) :
    (logDet (X.discord Y d g)).toAdd = Digit.logP p * (X.degree - (Y.degree : ℝ)) := by
  rw [discord,map_mul logDet,map_mul logDet,logDet_rat,map_inv,mul_one]
  simp only [toAdd_mul,toAdd_inv,log_adjusted]
  ring

variable {X Y} {d : S.Dial} {m : ℤ} {ε : ℝ} {g : MGL S.n F}

lemma Evidence.arch (h : X.Evidence Y d m ε g) :
    ‖1 - (S.infinityW (X.discord Y d g)).val‖ ≤ ε := by
  obtain ⟨D,_,he,hW⟩ := h
  have hd : (S.infinityW (rat g)).val = mapQ ℝ D := by
    ext i j
    change Adele.real ((S.W (rat g)).val i j) = _
    simp [hW]
  rw [transR,← hd,← Units.val_mul,← Units.val_mul,
    X.retTrack_real,Y.retTrack_real] at he
  rw [discord,map_mul,map_mul,map_inv]

  let H := (S.infinityW (Y.adjusted d))⁻¹ * S.infinityW (rat g) *
    S.infinityW (X.adjusted d)
  let t := swell S.Main (.ofAdd d.mainScale)
  have ht : t * H = H * t := swell_comm ..
  have he' : ‖1 - (t⁻¹ * (H*t)).val‖ ≤ ε := by
    unfold H t
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using he
  rwa [← ht,inv_mul_cancel_left] at he'

lemma Evidence.localWhole (h : X.Evidence Y d m ε g) (q : Nat.Primes) :
    Whole (((Y.retTrack d (-m)).fin q)⁻¹ * (S.Wp q (rat g) * (X.retTrack d m).fin q)) := by
  obtain ⟨D,hc,_,hW⟩ := h
  have hd : (S.Wp q (rat g)).val = mapQ ℚ_[q.val] D := by
    ext i j
    change Adele.padic q.val ((S.W (rat g)).val i j) = _
    simp [hW]
  rw [← lat_le_iff_whole, ← carries_val,hd]
  exact hc q


variable [HaveRep]

lemma fin_here :
    (X.retTrack d m).fin p = S.Wp p (X.adjusted d) * uniform p S.Main ^ m := by
  rw [retTrack,period,fin_atP,X.Wp_adjusted]
  exact ((uniform_commute _).zpow_left _).eq

lemma fin_away {q : Nat.Primes} (hq : q.val ≠ p.val) :
    (X.retTrack d m).fin q = S.Wp q (X.adjusted d) * S.shearP q := by
  rw [retTrack,period,fin_atP_of_ne _ _ hq,X.Wp_adjusted]
  exact X.main_fin ..

lemma Evidence.away (h : X.Evidence Y d m ε g) {q : Nat.Primes} (hq : q.val ≠ p.val) :
    primePart q (X.discord Y d g) ∈ S.Kp q := by
  rw [← S.rep.level,discord,map_mul,map_mul,map_inv]
  simpa only [fin_away hq,_root_.mul_inv_rev,mul_assoc] using h.localWhole q

lemma Evidence.here (h : X.Evidence Y d m ε g) :
    Whole ((uniform p S.Main ^ (-m))⁻¹ * S.Wp p (X.discord Y d g) *
      uniform p S.Main ^ m) := by
  rw [discord,map_mul,map_mul,map_inv]
  simpa only [fin_here,_root_.mul_inv_rev,mul_assoc] using h.localWhole p



variable (p S)

lemma discord_bound (m : ℤ) :
    ∃ U : Set (AtPrime S.n F p), IsCompact U ∧ ∀ h,
      Whole ((uniform p S.Main ^ (-m))⁻¹ * S.Wp p h * uniform p S.Main ^ m) →
      primePart p h ∈ U := by
  let A := uniform p S.Main ^ (-m)
  let B := uniform p S.Main ^ m
  obtain ⟨U,hU,bound⟩ := S.rep.proper p (‖A.val‖ * Fintype.card S.Main * ‖(B⁻¹).val‖)
  refine ⟨U,hU,fun h hh => bound h fun i j => ?_⟩
  let D := A⁻¹ * S.Wp p h * B
  have hd : ‖D.val‖ ≤ Fintype.card S.Main := by
    rw [linfty_opNorm_def]
    norm_cast
    refine Finset.sup_le fun i _ => ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => show ‖D.val i j‖₊ ≤ 1 from hh i j)
  have hj : ‖(S.Wp p h).val i j‖ ≤ ‖(S.Wp p h).val‖ := by
    simpa [mulVec_single,Pi.norm_single] using (norm_le_pi_norm _ i).trans
      (linfty_opNorm_mulVec (S.Wp p h).val (Pi.single j 1))
  apply hj.trans
  rw [show S.Wp p h = A * D * B⁻¹ by unfold D; group]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) (norm_nonneg _))
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
