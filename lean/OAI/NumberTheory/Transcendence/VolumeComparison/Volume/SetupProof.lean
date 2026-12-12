module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Setup
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.LocalRowEstimate
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Row tensor bookkeeping

For the sector count, use Mathlib directly (compare PeriodRelations GB Lower).
The gap-cost bound is numeric rearrangement as e.g. in PeriodRelations Cal Draw.
-/

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Puiseux Real

public theorem gap_cost (d : Level) {L V A : ℝ} (h : d.lam^2 * L ≤ (d.R/d.k)^2 * V)
    (ha : 0 < A) :
    (A*d.lam)^2 * L / (A*(d.R/d.k)) ≤ V * ((A/d.k)*d.R) := by
  rw [div_le_iff₀ (mul_pos ha (div_pos d.R_pos d.k_pos)), mul_pow, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (le_of_eq (by ring))

variable {M : PortLayout} {Y : Finset ℝ}
  {Q C J K : Type} [Fintype Q] [Nonempty Q] [Fintype C] [Nonempty C]
  [Fintype J] [Field K] [NumberField K]
  {T : Test M Y Q C J K}

omit [NumberField K] [Nonempty C] in
public theorem Format.hub_dim {d : Level} {N : ℝ} (h : T.Format d N) :
    d.lam^2 * log (Fintype.card (Q × M.port)) ≤ (d.R/d.k)^2 * (5*N) := by
  rw [Fintype.card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity), mul_add]
  have hq : log (Fintype.card Q) ≤ N :=
    (log_le_self (by positivity)).trans
      ((Nat.cast_le.mpr (Fintype.card_le_of_embedding T.pivot)).trans h.cols)
  have : d.lam^2 * log (Fintype.card Q) ≤ (2 * (d.R/d.k))^2 * N :=
    mul_le_mul_of_nonneg (pow_le_pow_left₀ d.lam_pos.le d.lam_le _) hq
      (sq_nonneg _) (zero_le_one.trans h.one)
  exact (add_le_add this h.dim).trans (le_of_eq (by ring))

private theorem cells_card (l : ℕ) :
    Nat.card (Cells C l) = Nat.choose (l + (Fintype.card C - 1)) (Fintype.card C - 1) := by
  classical
  rw [show Cells C l = ↑((Finset.univ (α := C)).finsuppAntidiag l) from by
      ext; simp [Cells, Finset.mem_finsuppAntidiag],
    Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    show Fintype.card C + l - 1 = l + (Fintype.card C - 1) from by
      have : 0 < Fintype.card C := by positivity
      omega, Nat.choose_symm_add]

private theorem setup : T.Setup where
  assemble e s h := by
    have g (v) (σ : K →+* Arith.completedAt v) :=
      (unladen _ _ _ _ _ _ T).1 e v σ _ _ _ s.m_nonneg (s.b_nonneg v σ) (s.h_nonneg v σ)
        (fun i c hc => ⟨(h i c hc).pole, (h i c hc).guard v σ⟩)
    exact ⟨(g none (Classical.ofNonempty)).1, fun v σ => by
      rw [GrowthBudget.puff_b, max_eq_left (log_nonneg (by exact_mod_cast Fintype.card_pos))]
      exact (g v σ).2⟩
  cells l i ν h := by
    obtain ⟨hp,hs⟩ := T.sector_valid h
    let f := Finsupp.equivFunOnFinite.symm fun c => (ν c).toNat
    have hh (c) : ν c = f c := (Int.toNat_of_nonneg (hp c)).symm
    exact ⟨f, Int.ofNat_inj.mp (by simpa [hh] using hs), hh⟩
  count l D := by rw [Nat.card_fun, cells_card, Nat.card_fin]
  cost d N A D h ha := by
    dsimp only
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    refine ⟨rfl, gap_cost d ?_ ha⟩
    rw [mul_left_comm, mul_left_comm _ (D:ℝ)]
    exact mul_le_mul_of_nonneg_left h.hub_dim (by positivity)

public theorem setup_solution : SetupClaim := by unfold SetupClaim; intros; exact setup

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
