module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Lift

/-!
# Lifting generated cuts and paying for time increments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

namespace Trial
open WC

lemma lift_gen (T : Trial S) {W t w : ℝ} {X : S.Sections}
    (hm : S.Module X) (hw : w ≤ W)
    (h : ∀ δ : ℝ, 0 ≤ δ → T.Lift W (t+δ) (X (w+δ))) :
    T.Lift W t (S.gen X w W) := by
  intro r hr
  have hd : Tendsto (fun n : ℕ => (W-w)/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
  let δ := (W-w)/(n+1:ℝ)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hw) (by positivity)
  change δ < W-t-r at hn
  suffices T.Lift W (t+δ) (S.gen X w W) by exact this r (by linarith)
  have e : W = w+(n+1:ℝ)*δ := by
    dsimp [δ]
    rw [mul_div_cancel₀ _ (by positivity),add_sub_cancel]
  have hpq : (⟨2,Nat.prime_two⟩:Nat.Primes) ≠ ⟨3,Nat.prime_three⟩ := by decide
  refine Lift.down (Lift.iSup (fun i => ?_)) (S.tape.gen_cover hm hpq hδ n e)
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  exact (h δ hδ).pow_pair _ _ (by positivity)
    (mul_nonneg (sub_nonneg.mpr hi) hδ) (by linarith)

variable (T : Trial S) {W t : ℝ}

lemma lift_pool (ht : 0 ≤ t) (hw : t + T.mu ≤ W) :
    T.Lift W t (T.pool t W) := by
  have : 0 ≤ T.mu := T.test.val.width_pos.le
  refine (T.lift_gen T.sigma_module (by linarith) (fun δ _ => T.lift_solutions W (t+δ))).sup
    (T.lift_gen T.zeroes_module hw (fun δ hδ => ?_))
  have h := T.lift_zeroes W (t+T.mu+δ) (by linarith)
  rwa [show t+T.mu+δ-T.mu = t+δ by ring] at h

/-- Adjusted price on a low slot. -/
def cash (W t : ℝ) (s : S.menu) (X : (S.slot s).obj.Cut) : ℝ :=
  s.val.a * (T.charged s W).price X - (W-t) * len X

theorem update (ht : 0 ≤ t) (hw : t + T.mu ≤ W) {ε} (hε : 0 < ε) :
    ∀ᶠ s in T.low W, ∀ X, (T.charged s W).Good X →
      ∃ Z, (T.charged s W).Good Z ∧ (S.ev s W).map (T.pool t W) ≤ Z ∧
        T.cash W t s X ≤ T.cash W t s Z + ε * s.val.width := by
  filter_upwards [T.lift_pool ht hw _ (sub_lt_self _ (half_pos hε))
    _ (half_pos hε)] with s hs X hx
  obtain ⟨Y,hy,p⟩ := hs
  refine ⟨X ⊔ Y,hx.sup p.good,hy.trans le_sup_right,?_⟩
  have h := p.add_le hx
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀' s.val.pos] at h
  have k : len (X ⊔ Y) - len X ≤ s.val.width :=
    (sub_le_self _ (len_nonneg _)).trans ((len_mono le_top).trans_eq (S.slot_vol s))
  unfold cash
  linarith only [h,mul_le_mul_of_nonneg_left k hε.le]

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
