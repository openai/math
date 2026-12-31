module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Gate

/-!
# Lag price test for a single grid

Unpacked arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open Filter
open scoped Topology

lemma within_lag {B L V H x : ℝ} (hl : 0 < L) (hv : 0 < V) (hx : 0 < x) :
    B+L < B + (x*L)/(x*V) * ((H+V) - (H - (B+L)) - B) := by
  rw [mul_div_mul_left _ _ hx.ne', show ((H+V) - (H - (B+L)) - B) = V + L by ring]
  rw [mul_add, div_mul_cancel₀ _ hv.ne']
  exact add_lt_add_right (lt_add_of_pos_right _ (by positivity)) _

/-- Fixed stenciling step η. Far extension V, duration xV.
Use center-to-terminal fee lag H-h; interpolate at duration x(H-h).
Bill using grid ratio A. Advance the center fee by η².
-/
structure ClarionLag (d : ℕ) (η m g h H A : ℝ) where
  V : ℝ
  x : ℝ
  pos : 0 < η
  dip : η < m
  center : 0 < h
  buffer : h < H
  gap : 0 < g
  size : 0 < A
  far : H < V
  rate : 0 < x
  span : H + V < x * V * g
  pay : η*η + (h/m + (d + (1 : ℝ))*η) * (η + x*(H-h)/A) < H-h

lemma eventually_lag (d : ℕ) {m g h H A : ℝ} (mp : 0 < m) (gp : 0 < g)
    (hp : 0 < h) (buffer : h < H) (size : h / m / g < A) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Nonempty (ClarionLag d η m g h H A) := by
  have p := div_pos hp mp
  have l := sub_pos.mpr buffer
  have a := (div_pos p gp).trans size
  have lt : 1/g < A / (h/m) :=
    (div_lt_div_iff₀ gp p).mpr (by simpa using (div_lt_iff₀ gp).mp size)
  obtain ⟨x, hi, lo⟩ := exists_between lt
  obtain ⟨V, hv⟩ := exists_gt (max H (H/(x*g - 1)))
  obtain ⟨hv, span⟩ := max_lt_iff.mp hv
  let fee (η : ℝ) := η*η + (h/m + (d + (1 : ℝ))*η) * (η + x*(H-h)/A)
  have ok : fee 0 < H-h := by
    simp only [fee, mul_zero, add_zero, zero_add]
    calc
      _ = (x * (h/m)) * ((H-h)/A) := by ring
      _ < A * ((H-h)/A) :=
        mul_lt_mul_of_pos_right ((lt_div_iff₀ p).mp lo) (div_pos l a)
      _ = _ := mul_div_cancel₀ _ a.ne'
  have ct : Continuous fee := by unfold fee; fun_prop
  have often : ∀ᶠ η in 𝓝 (0 : ℝ), η < m ∧ fee η < H-h :=
    (gt_mem_nhds mp).and (ct.continuousAt.eventually (gt_mem_nhds ok))
  filter_upwards [self_mem_nhdsWithin,
    often.filter_mono nhdsWithin_le_nhds]
  rintro η pos ⟨dip, pay⟩
  refine ⟨V, x, pos, dip, hp, buffer, gp, a, hv, lt_trans (by positivity) hi, ?_, pay⟩
  have hp : 0 < x*g - 1 := sub_pos.mpr ((div_lt_iff₀ gp).mp hi)
  linarith only [(div_lt_iff₀ hp).mp span]

open Crystal

lemma stencil_climb {ι : Type*} {z : ι → ℝ} {η m h : ℝ}
    (pos : 0 < η) (dip_step : η < m) (hz : ∀ i, m ≤ z i)
    (D : (ι → ℝ) → ℝ → Prop) (start : D z 0)
    (mono : ∀ {x t y s}, D x t → x ≤ y → s ≤ t → D y s)
    (radial : ∀ {B t}, D z B → 0 < t → t ≤ (1 : ℝ) → D (t • z) (t * B))
    (step : ∀ B, 0 ≤ B → B < h → D z B →
      (∀ i, D (rise z η i) B) → D (dip z η) (B - η * (h/m)) →
      D z (B + η*η)) :
    D z h := by
  classical
  by_contra miss
  have low {B} (p : D z B) : B < h :=
    lt_of_not_ge (fun ge => miss (mono p le_rfl ge))
  suffices ∀ n : ℕ, D z (n * (η*η)) by
    obtain ⟨n, hn⟩ := exists_nat_gt (h/(η*η))
    exact not_lt_of_gt (low (this n)) ((div_lt_iff₀ (by positivity)).mp hn)
  intro n
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    apply step _ (by positivity) (low ih) ih
    · intro i
      refine mono ih (fun j => ?_) le_rfl
      unfold rise
      rw [Pi.add_apply, Pi.single_apply]
      split <;> simp [pos.le]
    · have mp := pos.trans dip_step
      let k := η/m
      have kp : 0 < k := div_pos pos mp
      have one : k < 1 := (div_lt_one mp).mpr dip_step
      refine mono (radial ih (sub_pos.mpr one) (sub_le_self _ kp.le)) ?_ ?_
      · intro i
        change (1-k)*z i ≤ z i - η
        rw [sub_mul, one_mul]
        apply sub_le_sub_left
        exact (div_mul_cancel₀ _ mp.ne').ge.trans
          (mul_le_mul_of_nonneg_left (hz i) kp.le)
      · rw [sub_mul, one_mul, show η*(h/m) = k*h by unfold k; ring]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (low ih).le kp.le) _

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
