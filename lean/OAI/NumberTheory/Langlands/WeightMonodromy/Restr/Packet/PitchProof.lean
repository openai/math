module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Calibration of pitch

An unramified slope pair is a shifted cluster with contact L. For
recognizing digits we alias a full-profile needle; keep all single-label
orders affordable by spreading across sufficiently many periods.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Real Set Fold

section

variable {G : Type} {P : PhaseData G} {u : ℝ}

private lemma cover_one [Finite G] (h : P.Valid) (hu : 0 ≤ u) (a : ℝ) :
    P.Full (P.e * u) ((Band.Ico a (a + P.L)).profile u) := by
  intro s r
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico h.L_pos s a).exists
  rw [zsmul_eq_mul] at hi
  rw [← P.fold_period _ s r i, PhaseData.fold, PhaseData.raw,
    StepProfile.fold_of_short _ h.L_pos _
      (StepProfile.lump_support _ _ (Band.support_profile_le ..)) hi,
    StepProfile.lump_fiber]
  generalize (P.step ^ i) r = t
  cases nonempty_fintype {g // P.row g = t}
  rw [tsum_fintype]
  simp [hi, hu, ← Nat.card_eq_fintype_card]
  rw [show Nat.card {g // P.row g = t} = P.e from h.card_fiber t]
  exact .inl rfl

private lemma plus {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (((Band.Ico 0 b).profile u) : StepProfile G) =
      (Band.Ico 0 a).profile u + (Band.Ico a b).profile u := by
  ext s g
  simp only [Band.profile_apply, Band.mem_Ico, StepProfile.add_apply, mem_Ico]
  split_ifs with h i j <;> grind

private lemma cover [Finite G] (h : P.Valid) (hu : 0 ≤ u) (n : ℕ) :
    P.Full (P.e * (n*u)) ((Band.Ico 0 (n*P.L)).profile u) := by
  intro s r
  induction n with
  | zero => simp [Band.Ico_eq_bot]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      plus (mul_nonneg (Nat.cast_nonneg n) h.L_pos.le) (le_add_of_nonneg_right h.L_pos.le),
      P.fold_add h.L_pos, ih, cover_one h hu _ s r]
    ring

private lemma alias_profile [Finite G] [Nonempty G] (h : P.Valid)
    (L : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ (b : ℝ) (x : StepProfile G),
      0 ≤ b ∧ P.Full b x ∧ x.Above 0 ∧
      b * (P.L / P.e) = w ∧ P.cost x ≤ w ∧ x.mass = Nat.card G * w ∧
      ∀ s g, x s g * L ≤ w := by
  have he : 0 < (P.e : ℝ) := Nat.cast_pos.mpr h.e_pos
  have hp := h.L_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (L/P.L) 0)
  have hn' := lt_of_le_of_lt (le_max_right _ _) hn
  let a : ℝ := n * P.L
  have ha := mul_pos hn' hp
  let u := w / a
  have hu := div_pos hw ha
  have hw' : n * u * P.L = w := by
    rw [mul_right_comm]
    exact mul_div_cancel₀ _ ha.ne'
  let J : Band G := Band.Ico 0 a
  have full := cover h hu.le n
  refine ⟨_, J.profile u, mul_nonneg he.le (mul_nonneg hn'.le hu.le), full, ?_, ?_, ?_, ?_, ?_⟩
  · intro s g hg
    exact (J.support_profile_le u (show (s,g) ∈ _ from hg)).1
  · rw [← mul_div_assoc, mul_assoc, hw', mul_div_cancel_left₀ _ he.ne']
  · exact (h.cost_le (fun r => P.peak_le _ (fun s => (full s r).le))).trans_eq hw'
  · rw [Band.mass_profile, Band.mass_Ico, sub_zero, max_eq_left ha.le, max_eq_left hu.le]
    calc
      _ = Nat.card G * (a * u) := by ring
      _ = _ := by rw [show a * u = w from mul_div_cancel₀ _ ha.ne']
  · have hL : L ≤ a := (div_le_iff₀ hp).mp ((le_max_left _ _).trans hn.le)
    intro s g
    calc
      _ ≤ u * a := mul_le_mul_of_nonneg
        ((J.profile_apply_le ..).trans (max_le le_rfl hu.le)) hL (StepProfile.nonneg ..) ha.le
      _ = w := div_mul_cancel₀ _ ha.ne'


variable {w b l : ℝ}

private lemma atom_support (g : G) (hl : l ≤ P.L) :
    (atom g b l w).support ≤ Band.Ico b (b + P.L) :=
  (Band.support_profile_le ..).trans
    ((Band.one_le_Ico ..).trans (Band.Ico_mono le_rfl (by gcongr)))

private lemma atom_cost [Finite G] [Nonempty G] (h : P.Valid)
    (g : G) (hw : 0 ≤ w) (hl : l ≤ P.L) :
    P.cost (atom g b l w) ≤ w * P.L :=
  h.cost_short (fun _ _ => (Band.profile_apply_le ..).trans (max_le le_rfl hw))
    (atom_support _ hl)

open Classical in
private lemma atom_raw (g : G) (hw : 0 ≤ w) (s r) :
    P.raw (atom g b l w) s r =
      if s ∈ Ico b (b+l) ∧ P.row g = r then w else 0 := by
  rw [PhaseData.raw_apply, tsum_eq_single g]
  · simp only [atom, Band.profile_apply, Band.mem_one, and_true, max_eq_left hw]
    split_ifs <;> grind
  · intro g' hne
    simp [atom, hne]

private lemma atom_veil (g : G) (hw : 0 ≤ w) (hl : l ≤ P.L) :
    P.Veil b w (atom g b l w) := by
  refine ⟨hw, atom_support g hl, fun s r => ?_⟩
  rw [atom_raw _ hw]
  split
  · exact .inr rfl
  · exact .inl rfl

private lemma atom_shift (h : P.Valid) (he : P.e = 1) {g g' : G}
    (hg : P.step (P.row g) = P.row g') (hw : 0 ≤ w) (hl : l ≤ P.L) :
    P.Cluster b 1 w P.L (atom g b l w) (atom g' (b+P.L) l w) := by
  refine ⟨atom_veil _ hw hl, ?_, ?_, h.L_pos.le, ?_⟩
  · simpa using atom_veil (b := b + P.L) g' hw hl
  · intro s r
    rw [atom_raw _ hw, atom_raw _ hw]
    classical
    simp [add_right_comm b P.L, ← hg, mem_Ico]
  · intro _ _ _ _ _ _
    exact .inr (by simp [PhaseData.cross, he])

end

theorem pitchAPI : PitchAPI where
  pitch {K P r s} h := {
    ramp := by intro _ _ _ hc; exact h.ramp_mark hc
    wide := by
      intro D v hu g b l w hl hw hd
      dsimp only
      have hp := r.label_valid v
      have hl' : l ≤ (r.phase v).L := hl.2.trans ((by norm_num : (1:ℝ)/10 ≤ 1/2).trans hp.L_bound)
      rw [← r.label_L v] at hd ⊢
      have he : (r.phase v).e = 1 := by
        have eq : (r.basePlace v).restrict (algebraMap ℚ K) = FinPlace.ratEquiv.symm v.p := by
          rw [Request.basePlace, FinPlace.restrict_rat, FinPlace.p_restrict]
        exact (FinPlace.unram_iff eq).mp hu
      exact h.cluster_needle (atom_shift hp he ((r.basePlace v).step_row g) hw.le hl')
        ((atom_cost hp _ hw.le hl').trans hd) ((atom_cost hp _ hw.le hl').trans hd)
    match_digit := by
      intro D q w hw hd
      obtain ⟨v, rfl⟩ := FinPlace.p_surjective (K := P) q
      obtain ⟨b, x, hb, hf, ha, e, hc, hm, ho⟩ :=
        alias_profile (r.label_valid v) (logPrime r.anchor) hw
      refine ⟨x, v, fun s g => (ho s g).trans hd, ?_, ?_⟩
      · rw [← K.card_G, ← hm]
        exact h.ramp_mark (hc.trans hd)
      · have hh := h.digit_needle hb hf ha (hc.trans hd) e hd
        rw [exp_zero, mul_one] at hh
        exact hh
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
