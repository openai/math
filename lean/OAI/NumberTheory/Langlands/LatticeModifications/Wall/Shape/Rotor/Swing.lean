module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Revolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price

/-!
# Rotation preserves validity of widths

Each panel's width is divided by its lap scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open Profile

private lemma band_rest {n p : ℕ} {α : Type} {w : Fin n ⊕ α → ℝ}
    (h : InBand p w) (i) :
    w (.inl (rest i)) < (p:ℝ)^wrap i * w (.inl i) := by
  rw [wrap]
  split
  · rw [zpow_one]
    exact h.ratio _ _
  · next hi =>
      rw [zpow_zero,one_mul]
      apply h.mono
      change (rest i).val < i.val
      simp [rest,hi]
      omega

private lemma of_rest {n p : ℕ} {α : Type} {w : Fin n ⊕ α → ℝ}
    (pos : ∀ i, 0 < w i)
    (h : ∀ i, w (.inl (rest i)) < (p:ℝ)^wrap i * w (.inl i)) :
    InBand p w := by
  cases n with
  | zero => exact ⟨pos, fun {i} => i.elim0, fun i => i.elim0⟩
  | succ n =>
    have mono : StrictMono (w ∘ Sum.inl) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have e : rest i.succ = i.castSucc := Fin.ext (by simp [rest])
      simpa [wrap,e] using h i.succ
    refine ⟨pos, mono, fun a b => ?_⟩
    have e : rest 0 = Fin.last n := Fin.ext (by simp [rest])
    have h0 := h 0
    rw [e,wrap,ite_eq_left (by simp),zpow_one] at h0
    exact lt_of_le_of_lt (mono.monotone (Fin.le_last a)) (h0.trans_le
      (mul_le_mul_of_nonneg_left (mono.monotone (Fin.zero_le b)) (Nat.cast_nonneg _)))

variable {R : Roster} {S : Shape R} (r : S.Rotor)

lemma lap_back (i) : r.symm.lap (r.panel i) = -r.lap i := by
  rcases i with ⟨i,j|j⟩
  · change -(r.wheel i).k ((r.wheel i).e.symm ((r.wheel i).e j)) = _
    rw [Equiv.symm_apply_apply]; rfl
  · rfl

lemma back_width (w) (i) :
    r.symm.width w i = w (r.panel i) * (R.p : ℝ)^r.lap i := by
  have h := r.symm.width_panel w (r.panel i)
  rw [lap_back,show r.symm.panel (r.panel i) = i from r.panel.symm_apply_apply i,
    zpow_neg, div_inv_eq_mul] at h
  exact h

lemma width_left (w) : r.symm.width (r.width w) = w := by
  have hp : 0 < (R.p : ℝ) := Nat.cast_pos.mpr (Fact.out : R.p.Prime).pos
  funext i
  rw [back_width,width_panel,div_mul_cancel₀ _ (zpow_pos hp _).ne']

lemma width_right (w) : r.width (r.symm.width w) = w := by
  have hp : 0 < (R.p : ℝ) := Nat.cast_pos.mpr (Fact.out : R.p.Prime).pos
  funext k
  obtain ⟨i,rfl⟩ := r.panel.surjective k
  rw [width_panel,back_width,mul_div_cancel_right₀ _ (zpow_pos hp _).ne']

lemma width_leg (w) (i j) :
    r.width w ⟨i,.inl ((r.wheel i).e j)⟩ =
      w ⟨i,.inl j⟩ / (R.p : ℝ)^(r.wheel i).k j :=
  r.width_panel w ⟨i,.inl j⟩

lemma valid_width {w} (h : S.ValidWidth w) :
    r.dst.ValidWidth (r.width w) := by
  have hp : 0 < (R.p : ℝ) := Nat.cast_pos.mpr (Fact.out : R.p.Prime).pos
  have pos (k) : 0 < r.width w k := by
    obtain ⟨⟨i,j⟩,rfl⟩ := r.panel.surjective k
    rw [width_panel]
    exact div_pos ((h i).pos j) (zpow_pos hp _)
  intro i
  apply of_rest (fun j => pos ⟨i,j⟩)
  intro j
  obtain ⟨k,rfl⟩ := (r.wheel i).e.surjective j
  rw [← (r.wheel i).e_rest, width_leg, width_leg, ← mul_div_assoc,
    div_lt_div_iff₀ (zpow_pos hp _) (zpow_pos hp _)]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (band_rest (h i) k) (zpow_pos hp _))
  rw [mul_right_comm, ← zpow_add₀ hp.ne', add_comm, (r.wheel i).cocycle,
    zpow_add₀ hp.ne', mul_right_comm]

lemma valid_width_iff (w) : r.dst.ValidWidth (r.width w) ↔ S.ValidWidth w :=
  ⟨fun h => r.width_left w ▸ r.symm.valid_width h, r.valid_width⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
