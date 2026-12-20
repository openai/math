module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Trial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


def boostWidth (W : ℝ) {L : ℕ} (i : Fin L) := W + i.val * log 2

lemma cofinal {L : ℕ} (hL : 0 < L) (W : ℝ) {P : Fin L → ℕ → Prop}
    (h : ∀ i, ∀ᶠ k in atTop, P i k) :
    ∀ᶠ v : ℝ in atTop, ∃ i k, P i k ∧
      v ≤ L * (k * log 2) + boostWidth W i ∧ L * (k * log 2) + boostWidth W i ≤ v+1 := by
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 (eventually_all.2 h)
  have pos : 0 < log 2 := by linarith [ln2_dn]
  filter_upwards [eventually_ge_atTop (W + k₀ * L * log 2)] with v hv
  let z := (v-W) / log 2
  let n := ⌈z⌉₊
  have hz : k₀ * (L:ℝ) ≤ z := (le_div_iff₀ pos).mpr (by linarith)
  have hk : k₀ ≤ n / L := by
    rw [Nat.le_div_iff_mul_le hL]
    exact_mod_cast hz.trans (Nat.le_ceil z)
  let i : Fin L := ⟨n % L, Nat.mod_lt _ hL⟩
  let k := n/L
  have e : i.val + L*k = n := Nat.mod_add_div n L
  refine ⟨i, k, h₀ k hk i, ?_⟩
  rw [show L * (k * log 2) + boostWidth W i = W + n * log 2 by
    rw [boostWidth, ← e]; push_cast; ring]
  have lo : v-W ≤ n * log 2 := (div_le_iff₀ pos).mp (Nat.le_ceil z)
  have upper : (n:ℝ)-1 ≤ z := sub_le_iff_le_add.mpr
    (Nat.ceil_lt_add_one (le_trans (by positivity) hz)).le
  have := (le_div_iff₀ pos).mp upper
  constructor <;> linarith [ln2_up]

lemma high_exists [NumberField K] (ϖ : 𝓞 K) (A B : ℝ) :
    ∃ H : ℝ, 1000 ≤ H ∧ A ≤ H ∧ B ≤ H ∧ dim K ≤ H ∧ HR.rad K ≤ H ∧
      (∀ σ : Arch K, ‖σ ϖ‖ ≤ H) ∧ Fintype.card (Chip (.wide (K := K))) ≤ H := by
  apply Eventually.exists (f := atTop)
  simp only [eventually_and, eventually_all]
  exact ⟨eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
    eventually_ge_atTop _, eventually_ge_atTop _, fun _ => eventually_ge_atTop _,
    eventually_ge_atTop _⟩

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder

open Payload Real Filter

theorem layouts : Layouts := by
  intro A hA
  let C := 1000000 * A * A
  have hC : A ≤ C := by unfold C; nlinarith
  refine ⟨C, hC, ?_⟩
  intro K _ _ _ _ ϖ B hB
  obtain ⟨H, high, highA, highB, highD, highRad, highTint, highN⟩ := high_exists ϖ A B
  have ha : 0 < A := by linarith
  have hh : 0 < H := by linarith
  refine ⟨overhead A H, highB.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro soft m L a scale g hg responses
  have hL := scale.pos.trans_le scale.lower
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  let W := Payload.span A H g L
  have big : (L:ℝ) ≤ W := by
    have h₁ : 1 ≤ deep H g L :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [log_nonneg hL'])
    calc
      _ = 1 * (1*L*1 : ℝ) := by ring
      _ ≤ 100 * (A*L*deep H g L) := by gcongr; norm_num
  let s (i : Fin L) : Stage K :=
    { A, hA, C
      hC := le_rfl
      ϖ, B, hB, H, high, highA, highB, highD, highRad, highTint, highN
      soft, m, L, a, scale, g, hg
      W := boostWidth W i
      lo := le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (by linarith [ln2_dn]))
      hi := by
        have hi : (i.val : ℝ) ≤ L := by exact_mod_cast i.isLt.le
        have := (mul_le_of_le_one_right (Nat.cast_nonneg i.val) ln2_up).trans (hi.trans big)
        change W + i.val * log 2 ≤ 2*W
        linarith }
  obtain ⟨U,hu,enough⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr fun i => (s i).enough)).exists
  refine ⟨U, hu, fun w₀ => ?_⟩
  filter_upwards [cofinal hL W (fun i => (s i).deliver responses (enough i) w₀)] with v h
  obtain ⟨i,k,hk,lo,hi⟩ := h
  intro b hb
  obtain ⟨d,good,dv,wide,l,valid⟩ := hk b hb
  exact ⟨d,good,dv.symm ▸ lo,dv.symm ▸ hi,wide,l,valid⟩

end OAI.NumberTheory.RankCircuits.Sharp.Encoder
