module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificateOps
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame

/-!
# Two applications of scalar column masks

* Fourier innovations antitone.
* Arrays with finitely many column choices.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Window Matrix Filter
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {W : Env ι} {J : Reg ι} [Sound] {X : ThermalReg W.thermalScale}
  {x : Index J → Cell W X} {y : Cell W ((J.post W).prod X)}

lemma DigitRing.mask (h : DigitRing J x y) (c : ∀ i, J i → ℂ)
    (s : ∀ i, J i → ℝ) (hc : ∀ i k, ‖c i k‖ = Real.exp (s i k / W.t i))
    {L : ℝ} (hs : ∀ i k, |s i k| ≤ L)
    (r : Index J → ℝ) (hr : ∀ j, ∀ᶠ i in W.U, s i (j i) = r j) :
    BoundedSurj W.thermalScale J J (fun i => diagonal (c i)) L ∧
    ∃ z, Pushes y z (fun i => diagonal (c i) ⊗ₖ 1) ∧
      DigitRing J (fun j => ShiftedLattice.shift (x j) (r j)) z := by
  have ne i k : c i k ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i k).trans_ne (Real.exp_pos _).ne')
  have fl : BoundedSurj W.thermalScale J J (fun i => diagonal (c i)) L := by
    refine ⟨.refl _, .of_bound (.of_forall fun i => ?_),
      fun i => diagonal (fun k => (c i k)⁻¹), fun i => ?_, .of_bound (.of_forall fun i => ?_)⟩
    · rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      exact fun k => (hc i k).trans_le (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_of_abs_le (hs i k)) (W.t_pos i).le))
    · simp [diagonal_mul_diagonal, ne, ← diagonal_one]
    · rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro k
      rw [norm_inv, hc, ← Real.exp_neg, Real.exp_le_exp, ← neg_div]
      exact div_le_div_of_nonneg_right (neg_le.mpr (neg_le_of_abs_le (hs i k))) (W.t_pos i).le
  obtain ⟨z, hz⟩ := (fl.kron_one X).exists_push (Y := (J.post W).prod X) y
  refine ⟨fl, z, hz, h.pushes (fun i k => c i k • 1) (fun j => ?_) ?_⟩
  · refine Pushes.of_inverse (U := fun i => (c i (j i))⁻¹ • 1)
      (fun i => by simp [smul_smul, ne])
      ((Sends.refl _).smul (Toll.of_bound ?_)) ?_
    · filter_upwards [hr j] with i hi
      rw [hc, hi]
    · have k : Toll W.thermalScale (fun i => ‖(c i (j i))⁻¹‖) (-r j) := by
        apply Toll.of_bound
        filter_upwards [hr j] with i hi
        rw [norm_inv, hc, hi, neg_div, Real.exp_neg]
      simpa [shift_shift] using (Sends.refl (ShiftedLattice.shift (x j) (r j))).smul k
  · convert hz using 1
    ext i ⟨p,a⟩ ⟨q,b⟩
    by_cases he : p = q <;> simp [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, kroneckerMap_apply, he]

lemma DigitRing.phase (h : DigitRing J x y) (hc : Cheap W.toPace J)
    (p : ∀ i, J i → ℂ) (hp : ∀ i j, ‖p i j‖ = 1) :
    Pushes y y (fun i => diagonal (p i) ⊗ₖ 1) := by
  obtain ⟨-, z, hz, g⟩ := h.mask p (fun _ _ => 0) (by simp [hp])
    (L := 0) (by simp) (fun _ => 0) (by simp)
  simp only [ShiftedLattice.shift_zero] at g
  exact (g.table.unique h.table hc) ▸ hz

lemma DigitRing.antitone [HasCellAction] {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {x : Index (belt P m) → Cell W X} {y : Cell W (beltP P m ◇ X)}
    (h : DigitRing (belt P m) x y) (hc : Cheap W.toPace (belt P m)) :
    Antitone fun p : Fin P => scan p (run (dftGate _ ⨷ idG) y) :=
  scan_antitone _ (dft_spin _ (h.phase hc _ (by simp)).sends)

/-- Finite array selection inside an optional subspace (e.g. of good
cells). -/
lemma select [HasCellAction] {n : ℕ} {L : ℝ} (v : Fin n → Cell W X)
    (h : ∀ p q, shift (v p) (-L) ≤ v q) (tag : ∀ i, J i → Fin n)
    (ok : Cell W ((J.post W).prod X) → Prop)
    (join : ∀ y z, ok y → ok z → ok (y ⊔ z))
    (img : ∀ p M z r, BoundedSurj W.thermalScale (J.prod X) (J.prod X) M r →
      Pushes (cellO W (J.post W) ⊠ v p) z M → ok z) :
    ∃ y, DigitRing J (fun j => v ((W.U.map fun i => tag i (j i)).lim)) y ∧ ok y := by
  obtain ⟨i⟩ := Filter.NeBot.nonempty (W.U : Filter ι)
  have hn : Nonempty (Fin n) := ⟨tag i Classical.ofNonempty⟩
  let t (j : Index J) := (W.U.map fun i => tag i (j i)).lim
  let b (p q : Fin n) := if p = q then (0:ℝ) else -L
  let a p (j : Index J) := shift (v p) (b p (t j))
  have self j : a (t j) j = v (t j) := by simp [a, b]
  have eq : (fun j => v (t j)) = Finset.univ.sup' Finset.univ_nonempty a := by
    funext j
    rw [Finset.sup'_apply]
    apply le_antisymm
    · exact (self j).symm.trans_le (Finset.le_sup' (fun p => a p j) (Finset.mem_univ _))
    · refine Finset.sup'_le _ _ (fun p _ => ?_)
      by_cases e : p = t j
      · rw [e]
        exact (self j).le
      · simp only [a, b, e, ite_false]
        exact h ..
  change ∃ y, DigitRing J (fun j => v (t j)) y ∧ ok y
  rw [eq]
  apply Finset.sup'_induction _ a (p := fun x => ∃ y, DigitRing J x y ∧ ok y)
  · rintro _ ⟨y, hy, ky⟩ _ ⟨z, hz, kz⟩
    exact ⟨_, hy.sup hz, join y z ky kz⟩
  intro p _
  let s i j := b p (tag i j)
  obtain ⟨fl,z,hz,arr⟩ := (spool_const J (v p)).mask
    (fun i j => Real.exp (s i j / W.t i)) s
    (fun _ _ => Complex.norm_of_nonneg (Real.exp_pos _).le)
    (L := |L|) (by intro ii jj; unfold s b; split <;> simp)
    (fun j => b p (t j)) (fun j => by
      have ht : Tendsto (fun i => tag i (j i)) W.U (nhds (t j)) := (W.U.map _).le_nhds_lim
      have hh : ∀ᶠ u in nhds (t j), u = t j := by simp [nhds_discrete]
      exact (ht.eventually hh).mono fun _ e => congrArg (b p) e)
  exact ⟨z, arr, img p _ z _ (fl.kron_one X) hz⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
