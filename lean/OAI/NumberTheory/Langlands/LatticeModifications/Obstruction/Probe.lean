module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Charged
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Energy
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Pairing

/-!
# A sharp variance witness is an approximate projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {d : L → ℝ} {Q X F : Score L} {μ V c ε : ℝ}

/-- An approximate majorant for centered costs. -/
structure Probe (d : L → ℝ) (μ V ε : ℝ) (Q : Score L) : Prop where
  finite : Q.L2
  norm : Q.nd2 0 ^ 2 ≤ V
  bound (X : Score L) : X.L2 →
    gross (center d μ) X ≤ Q.npair X + ε * X.nd2 0

lemma Probe.distance (h : Probe d μ V ε Q) (hf : F.L2)
    (zero : Q.npair F = 0) (hx : X.L2) :
    gross (center d μ) X ≤ √V * X.nd2 F + ε * X.nd2 0 := by
  refine (h.bound X hx).trans (add_le_add_left ?_ _)
  have l := (abs_le.mp (pair_sub hx hf h.finite)).2
  rw [X.npair_comm Q,F.npair_comm Q,zero,sub_zero,mul_comm] at l
  exact l.trans (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h.norm) (X.nd2_nonneg _))

lemma Probe.fuse (h : Probe d μ V ε Q) {U : ℝ} (hu : 0 ≤ U) (hx : X.L2) :
    gross (center d μ) X + √U * X.nd2 Q - X.nd2 0 ^ 2/2 ≤
      (V+U)/2 + ε * X.nd2 0 := by
  rw [X.nd2_comm Q]
  linarith only [h.bound X hx,h.norm,Score.nd2_sq h.finite hx,
    Q.nd2_zero_sq, X.nd2_zero_sq, sq_nonneg (√U - Q.nd2 X), Real.sq_sqrt hu]

namespace Calm

abbrev aim (d : L → ℝ) (μ : ℝ) := slope (center d μ)

lemma aim_mean (h : Calm d μ V) (r : Regular d c) : (aim d μ).mean = 0 := by
  rw [aim,(r.center μ).mean,center,h.mean]
  ring

lemma aim_norm (h : Calm d μ V) (r : Regular d c) :
    (aim d μ).nd2 0 ^ 2 ≤ V := by
  have b := h.bound _ (r.center μ).bounded.l2
  rw [(r.center μ).earn_slope] at b
  unfold aim
  linarith only [b]

lemma gross_bound (h : Calm d μ V) (r : Regular d c) (hx : X.L2) :
    gross d X ≤ (√V + |μ|) * X.nd2 0 := by
  have i := ((r.center μ).le_pair hx).trans
    ((pair_le (r.center μ).bounded.l2 hx).trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (h.aim_norm r)) (X.nd2_nonneg _)))
  rw [r.gross_center μ hx.l1] at i
  have w : μ * X.nmean ≤ |μ| * X.nd2 0 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (nmean_le hx) (abs_nonneg μ)
  linarith only [i,w]

lemma probe (h : Calm d μ V) (r : Regular d c)
    (hp : 0 < ε) (hq : Q.L2) (qn : Q.nd2 0 ^ 2 ≤ V)
    (qe : V/2 - ε^2/2 ≤ earn (center d μ) 0 Q) :
    Probe d μ V ε Q := by
  refine ⟨hq,qn,fun X hx => ?_⟩
  have ne : (slope (center d μ)).nd2 Q ≤ ε := by
    apply le_of_sq_le_sq _ hp.le
    have l := h.aim_norm r
    unfold aim at l
    linarith only [l,qe,(r.center μ).gap_zero hq]
  have b := (abs_le.mp (pair_sub (r.center μ).bounded.l2 hq hx)).2.trans
    (mul_le_mul_of_nonneg_right ne (X.nd2_nonneg _))
  linarith only [b,(r.center μ).le_pair hx]

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    {g : M → ℝ} {f : RankHom L M}

/-- The base centered slope still controls after padding, if it was
already near the padded variance bound. No rank assumptions. -/
lemma probe_up (h : Calm d μ V) (u : Up f d g) (k : Calm g μ V)
    (hp : 0 < ε)
    (sharp : ∃ G : Score L, G.L2 ∧ V/2 - ε^2/2 ≤ earn (center d μ) 0 G) :
    Probe g μ V ε (f.mapScore (aim d μ)) := by
  obtain ⟨_,r⟩ := u.reg
  obtain ⟨_,s⟩ := u.reg'
  have q : (aim d μ).L2 := (r.center μ).bounded.l2
  rcases f.scale_nonneg.eq_or_lt with z|p
  · have w : rk (⊤ : M) = 0 := by rw [f.rk_top_scale,← z,zero_mul]
    have v := (sq_nonneg _).trans (h.aim_norm r)
    refine ⟨q.mapScore f, ?_, fun X _ => ?_⟩
    · simpa [Score.nd2,w] using v
    · simp [Score.nd2,gross,Score.npair,w]
  · apply k.probe s hp (q.mapScore f)
    · rw [f.nd2_mapScore_zero p]
      exact h.aim_norm r
    · obtain ⟨G,hg,e⟩ := sharp
      have l := (u.center μ).earn_le p q.l1 0
      rw [RankHom.mapScore_zero] at l
      apply e.trans (le_trans _ l)
      rw [aim,(r.center μ).earn_slope]
      exact (le_add_of_nonneg_right (by positivity)).trans ((r.center μ).gap_zero hg)

end Calm
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
