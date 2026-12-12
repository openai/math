module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Recovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Absorb


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Winding Presentation Batch ShiftedLattice Window Filter

open Circuit Disk Metric Matrix
open scoped Kronecker

section
variable {ι : Type}

/-- Phase choice at the desired radius. -/
structure Look (t : ℝ) (z : ι → ℂ) : Prop where
  pos : 0 < t
  norm (i : ι) : ‖z i‖ = radius t

lemma Look.live {t : ℝ} {z : ι → ℂ} (h : Look t z) : Live z :=
  fun i => (h.norm i).trans_le (radius_lt h.pos).le

lemma Look.ne_zero {t : ℝ} {z : ι → ℂ} (h : Look t z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h.norm i).trans_ne (Real.exp_pos _).ne')

variable {W : Env ι} [Sound] [HasCellAction] [HasInterchange] {X : ThermalReg W.thermalScale}
variable {S : Disk.Pad W X} {z : ι → ℂ} {t : ℝ}
variable {F : Cell W X} {L : ℝ}
variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
variable {p : Fin P}

def SafeTail (w : ThermalScale ι) (m : ι → ℕ) (L t : ℝ) (p : Fin P) : Prop :=
  ∀ b < 4*L, ∀ᶠ i in w.U, b ≤ w.temp i * ((P - (p.val:ℝ) - 1) * m i * t)
local notation "N" => length P m

omit [HasInterchange] [Sound] [HasCellAction] [NeZero P] [∀ i, NeZero (m i)] in
lemma curl_guard (gp : SafeTail W.thermalScale m L t p) (pick : Look t z) :
    Fare W (fun i => curl (N i) (z i) * into p (m i)) (-(4*L)) := by
  intro a ha
  filter_upwards [gp (-a) (neg_lt.mp ha)] with i hi
  rw [← neg_neg a]
  apply (norm_curl_into p _ (pick.norm i) pick.pos.le).trans
  exact Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr
    (by rw [mul_neg]; exact neg_le_neg hi))

/-- On a good window, the uncertain tail is negligible: the triangle
really sends into the window innovation. -/
lemma feed_kept (gp : SafeTail W.thermalScale m L t p)
    (h : Box S F L) (hc : Cheap W.toPace (rack N)) (pick : Look t z) :
    Kept S (shift (motif N F) (-(2*L))) z (feed N S z) p := by
  have peer : ComparableDims W.thermalScale (rack m) (rack N) := (belt_peer ..).symm
  have little := motif_shift peer (curl_guard gp pick) S.x
  have tail := (spill_sends h hc pick.live).shift (-(4*L))
  rw [shift_shift, show 2*L + -(4*L) = -(2*L) by ring] at tail
  have error := (little.trans tail).trans ((pick.live.twist_sends N F).shift _)
  have low := (h.feed hc pick.live).lower
  have inc := motif_shift peer (.of_bdd (.of_forall fun i => norm_into p (m i))) S.x
  rw [shift_zero] at inc
  have main := inc.trans (feed_pushes N S pick.live).sends
  have k := (main.sub (error.post low)).congr fun i => (triangle_into_eq ..).symm
  refine ⟨low, error.congr ?_, k,
    (scan_sends p _ k (fun _ => triangle_into_prior _ _ _ _)).congr fun _ => triangle_into ..⟩
  intro i
  change _ = (bank (S.mat i) (N i) (z i) - triangle (S.mat i) (N i) (z i)) *
    (into p (m i) ⊗ₖ 1)
  rw [Matrix.sub_mul, triangle_into_eq, sub_sub_cancel]

lemma scan_triangle (gp : SafeTail W.thermalScale m L t p)
    (h : Box S F L) (hc : Cheap W.toPace (rack N)) (pick : Look t z) :
    Sends (motif m S.x) (scan p (feed N S z)) (fun i => triangle (S.mat i) (m i) (z i)) :=
  (feed_kept gp h hc pick).window

end

/-! ## RMS form -/

section

variable {P : ℕ}

def rms (d : Fin P → ℝ) : ℝ := √((∑ p, d p ^ 2) / P)

lemma rms_mono {d e : Fin P → ℝ} (hd : ∀ p, 0 ≤ d p) (h : ∀ p, d p ≤ e p) :
    rms d ≤ rms e := by
  unfold rms
  gcongr
  · exact hd _
  · exact h _

open WithLp in
lemma rms_add (d e : Fin P → ℝ) :
    rms (fun p => d p + e p) ≤ rms d + rms e := by
  have eq (v : Fin P → ℝ) : rms v = ‖toLp 2 v‖ / √P := by
    rw [rms, Real.sqrt_div (by positivity), EuclideanSpace.norm_eq]
    simp
  rw [eq, eq, eq, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (toLp 2 d) (toLp 2 e)) (by positivity)

variable [NeZero P]
lemma rms_const {c : ℝ} (hc : 0 ≤ c) : rms (fun _ : Fin P => c) = c := by
  rw [rms, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (NeZero.pos P)).ne', Real.sqrt_sq hc]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
