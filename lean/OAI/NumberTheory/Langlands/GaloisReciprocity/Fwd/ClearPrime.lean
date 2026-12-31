module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Clear
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
public import OAI.NumberTheory.Langlands.PNT.IdealTheorem
import OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff.Smooth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ClearWeight
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Preparation
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-! Standard PNT input from good primes and cancellation. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open FRep _root_.Filter
open scoped Topology ComplexConjugate

variable {a : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}

open PNT WeightMonodromy Frequency

set_option autoImplicit false

open Real in
private lemma decay {b C t : ℝ} (ht : 1 ≤ t) (hb : b < 1) (hc : 0 ≤ C) :
    C * t ^ b ≤ (C * exp (1 - b)) * t * exp (-(1 - b) * √(log t)) := by
  have h0 : 0 < t := by linarith
  calc
    _ ≤ C * exp ((1 - b) + log t + -(1 - b) * √(log t)) := by
      gcongr
      rw [rpow_def_of_pos h0]
      have sq : √(log t) ≤ 1 + log t := by
        nlinarith [sq_sqrt (log_nonneg ht), sq_nonneg (√(log t) - 1)]
      exact exp_le_exp.mpr (by nlinarith)
    _ = _ := by rw [exp_add, exp_add, exp_log h0]; ring

-- The prepared data for the non-Tate case have integral raw traces.
-- Apply P7 smooth + unsmooth to get power saving for the normalized traces,
-- compare lem:g-haar over ℚ.
private lemma pnt_zero (smooth : LT.Smooth)
    {s : FinPlace ℚ → ℂ} (hp : Prepared ℓ s) : HasPNT (ideals ℚ) s 0 := by
  obtain ⟨f, i, E, t, C, β, σ, hf, hj, hE, hβ, h, hz⟩ := hp
  obtain ⟨b, hb, D, hD, r⟩ := Cutoff.of_smooth smooth hf hj (ι := i)
    (t := fun v ↦ (t v : AlgClosure ℚ)) (C := C) hE zero_lt_one hβ (by
      filter_upwards [h] with v hv
      refine ⟨(t v).property, hv.1, ?_, hv.2.2.map E.val⟩
      rw [Nat.cast_one, one_mul]
      exact hv.2.1.map E.val) σ (w := s) (by
        filter_upwards [hz] with v hv
        rw [hv, smul_smul, Real.rpow_def_of_pos (by exact_mod_cast v.q_pos),
          ← Real.exp_add, mul_neg, mul_comm β, add_neg_cancel, Real.exp_zero, one_smul])
  refine ⟨1 - b, sub_pos.mpr hb.2, D * Real.exp (1 - b), by positivity, fun t ht ↦ ?_⟩
  rw [smul_zero, sub_zero]
  exact (r t ht).trans (decay ht hb.2 hD.le)

private lemma seq_eq :
    (note ι a X · 1) = traceSeq ι a X := by
  funext v
  rw [traceSeq, neg_div, Real.rpow_neg (by positivity)]
  simp [note, pitchWeight, timbre, aFrobTrace]

variable [PeriodRings] [GeoAPI] [IdealTheorem] [GoodPrimeTheorem]

private lemma simple_pnt (smooth : LT.Smooth) (h : Clear ι a X) (hs : X.Simple) :
    ∃ d : ℕ, (a = 0 → d = homDim 1 X) ∧
      HasPNT (ideals ℚ) (note ι a X · 1) (d : ℂ) := by
  by_cases hn : noTate a X
  · refine ⟨0, fun ha ↦ ?_, ?_⟩
    · exact (simple_one.homDim_zero hs (fun i ↦ hn 0 (by omega) (by simpa using i.symm))).symm
    · rw [seq_eq, Nat.cast_zero]
      exact pnt_zero smooth (prepare ι hs h.geo (h.arithWeight_eq hs) hn)
  unfold noTate at hn
  push Not at hn
  obtain ⟨k, rfl, e⟩ := hn
  refine ⟨1, fun ha ↦ ?_, ?_⟩
  · rw [Iso.homDim (Iso.refl _) e, show k = 0 by omega,
      tateLine_zero, simple_one.homDim_self]
  suffices s : HasPNT (ideals ℚ) (note ι (2 * k) (tateLine ℚ ℓ k) · 1) 1 by
    unfold note
    rwa [e.char, Nat.cast_one]
  rw [seq_eq]
  have H : HasPNT (ideals ℚ) (fun _ ↦ (1 : ℂ)) 1 := by
    simpa using (IdealTheorem.all ℚ).map Complex.ofRealCLM
  exact H.congr_cofinite (tate_line (p := ℓ) ι k)

theorem clearPNT (smooth : LT.Smooth) : ClearPNT := by
  constructor
  intro ℓ _ ι a X h
  refine h.induction (P := fun X ↦ ∃ d : ℕ, (a = 0 → d = homDim 1 X) ∧
    HasPNT (ideals ℚ) (note ι a X · 1) (d : ℂ)) ?_ ?_ ?_ (fun _ ↦ simple_pnt smooth)
  · intro U V e g
    unfold note
    rw [← e.char, ← Iso.homDim (Iso.refl _) e]
    exact g
  · refine ⟨0, by simp, ?_⟩
    simpa [note] using HasPrimeLaw.zero (E := ℂ) .std (ideals ℚ)
  · rintro U V _ _ ⟨d, hd, g⟩ ⟨e, he, k⟩
    refine ⟨d + e, fun ha ↦ by simp [hd ha, he ha], ?_⟩
    simpa [note_prod] using g.add k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
