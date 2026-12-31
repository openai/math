module

public import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.ProjectionSlice

/-!
# Helpers for covariance and conditioning

For covariance, we pair the total with subscores as in P1,
bookkeeping the scalar expressions via a function of slot count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

theorem nonpos_superadd (a : ℕ → ℝ) (C : ℝ)
    (hs : ∀ i j, a i + a j ≤ a (i+j))
    (hb : ∀ i, a i ^ 2 ≤ C * i)
    (n : ℕ) : a n ≤ 0 := by
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (C*n/a n ^ 2))
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (le_max_left ..) hk
  have h (j : ℕ) : j * a n ≤ a (j*n) := by
    induction j with
    | zero =>
      have h0 : a 0 = 0 := by have := hb 0; norm_num at this; nlinarith
      simp [h0]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, Nat.succ_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (hs _ _)
  have h1 := (pow_le_pow_left₀ (by positivity) (h k) 2).trans (hb _)
  push_cast at h1
  have h2 := (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt (le_max_right ..) hk)
  linarith [mul_lt_mul_of_pos_left h2 kp]

/-- Pairing total versus partial unions gives subadditivity in one
slot count (opposite the usual concavity/superadditivity).
`v` is squared norm, `b` the cross pairing. -/
theorem subadd_cross (v : ℕ → ℝ) (b : ℕ → ℕ → ℝ)
    (hv : ∀ i j, v (i+j) = v i + v j + 2 * b i j)
    (htot : ∀ i j k, (v i + b i (j+k)) + (v j + b j (i+k)) ≤
      v (i+j) + b (i+j) k)
    (i j k : ℕ) :
    b i (j+k) ≤ b i j + b i k := by
  have h := hv j (i+k)
  rw [← add_assoc, add_comm j i] at h
  linarith [htot i j k, hv i j, hv i k, hv (i+j) k]

open MeasureTheory Filter Score
open scoped _root_.Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G : Score L}

/-- Zero covariance and cut inequalities imply cut equalities. -/
theorem cut_zero (hf : F.L2) (hg : G.L2) (hf0 : F.mean = 0) (h : F.pair G = 0)
    (hle : ∀ t, F.pair (.ind (G.ge t)) ≤ 0) (t : ℝ) :
    F.pair (.ind (G.ge t)) = 0 := by
  obtain ⟨i,e⟩ := hf.pair_by_layer hg
  rw [h] at e
  have hp : ∀ᵐ z ∂volume, -(F.pairLayer G z) = 0 := by
    have hm : ∀ᵐ z ∂volume, 0 ≤ -(F.pairLayer G z) :=
      .of_forall fun z => by simp [pairLayer, hf0, hle]
    exact (integral_eq_zero_iff_of_nonneg_ae hm i.neg).mp (by rw [integral_neg, ← e, neg_zero])
  have freq : ∃ᶠ z in 𝓝[<] t, -(F.pairLayer G z) = 0 := by
    intro no
    obtain ⟨a,ha,u⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp no
    have z := measure_mono_null u (ae_iff.mp hp)
    change a < t at ha
    simp [ha.not_ge] at z
  obtain ⟨s,hs,he⟩ := frequently_iff_seq_forall.mp freq
  simp [pairLayer, hf0] at he
  obtain ⟨hs,hl⟩ := tendsto_nhdsWithin_iff.mp hs
  exact tendsto_nhds_unique (pair_ge_lim hf.l1 G hs (hl.mono fun _ hi => le_of_lt hi))
    (tendsto_const_nhds.congr fun j => (he j).symm)

theorem slice_split_add (hf : F.L1) (hg : G.L1) {a b : L} (h : a ≤ b)
    (he : a = ⊥ ∨ b = ⊤) (hf0 : (F.slice h).mean = 0) (hg0 : (G.slice h).mean = 0)
    (h0 : ((F+G).slice h).mean = 0) :
    (F+G).slice h = F.slice h + G.slice h := by
  have i := (hf.add hg).slice h
  have j := (hf.slice h).add (hg.slice h)
  have eq : ((F+G).slice h).mean = (F.slice h + G.slice h).mean := by
    rw [h0, mean_add (hf.slice h) (hg.slice h), hf0, hg0, add_zero]
  rcases he with rfl | rfl
  · exact (eq_of_le_of_mean_ge j i (add_slice_le_slice_add F G _) eq.le).symm
  · exact eq_of_le_of_mean_ge i j (slice_add_le_add_slice F G _) eq.ge

end OAI.NumberTheory.Langlands.Separation
