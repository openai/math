module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FocusFee

/-!
# Picking tolerance and fresh centers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Filter
open scoped _root_.Topology

namespace Picker
variable {R : Arith} {H : Axes R} {l : Lens} {δ : ℝ} (p : Picker H l δ)

structure Fine (M ε β : ℝ) : Prop where
  pos : 0 < ε
  bp : 0 < β
  half : β ≤ 1/2
  grade : 2 * β ≤ M⁻¹
  loss : p.W * (p.m*p.W*ε) * l.f ≤ p.reserve / 2
  small : (p.budget + p.W * (3*l.f)) * ε < β * (p.reserve / 2)
  long : M * p.W * ε ≤ 1
  narrow : p.m * p.W * ε < 1
  room : p.r + ε ≤ δ * p.W

theorem fine (L : ∀ {w : ℝ}, 0 < w → (H w).Law) (M : ℝ) (h : 0 < M) :
    ∃ ε β, p.Fine M ε β := by
  let β := min 1 M⁻¹ / 2
  have b : 0 < β := half_pos (lt_min one_pos (inv_pos.mpr h))
  have r := half_pos (p.reserve_pos L)

  have tiny (a : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] 0, a * ε < c := by
    have k : Tendsto (fun ε => a*ε) (𝓝[>] 0) (𝓝 (a*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact k (gt_mem_nhds (by simpa))
  suffices ∀ᶠ ε in 𝓝[>] 0, p.Fine M ε β by
    obtain ⟨ε,e⟩ := this.exists
    exact ⟨_,_,e⟩
  filter_upwards [self_mem_nhdsWithin, tiny ((p.W:ℝ) * p.m * p.W * l.f) r,
    tiny (p.budget + p.W * (3*l.f)) (mul_pos b r), tiny (M * p.W) one_pos,
    tiny ((p.m:ℝ)*p.W) one_pos, tiny 1 (sub_pos.mpr p.room)] with ε pos loss small long narrow room
  refine ⟨pos, b, ?_, ?_, ?_, small, long.le, narrow, ?_⟩
  · unfold β; linarith [min_le_left 1 M⁻¹]
  · unfold β; linarith [min_le_right 1 M⁻¹]
  · linarith only [loss]
  · linarith only [room]

end Picker

private lemma balanced_zero {n : ℕ} (e : Fin n → ℤ) (h : ∀ i, |e i| ≤ 1)
    (z : ∑ i, e i * 2^(i.val) = 0) : ∀ i, e i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at z
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at z
    have s := abs_le.mp (h 0)
    refine Fin.cases (by omega) (ih (fun i => e i.succ) (fun _ => h _) ?_)
    omega

theorem fresh_centers (s : Spin) {m : ℕ} (hm : 0 < m) (a : ℝ) :
    ∃ b : Fin s.d → ℚ, ∀ e, Signed (s := s) e →
      ∃ c : ℤ, (c : ℝ) = newCenter (s := s) m e (fun i => b i) ∧ a ≤ |(c : ℝ)| := by
  obtain ⟨P,hP⟩ := exists_nat_gt a
  refine ⟨fun i => 2^i.val * P, ?_⟩
  rintro e ⟨h,i,k⟩
  let x : ℤ := ∑ j, e j * 2^j.val
  have hx : x ≠ 0 := fun z => k (balanced_zero e h z i)
  refine ⟨m * (x * P),?_,?_⟩
  · unfold x newCenter
    push_cast
    simp only [Finset.sum_mul, mul_assoc]
  · have h1 : 1 ≤ |x| := Int.add_one_le_iff.mpr (abs_pos.mpr hx)
    push_cast
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact hP.le.trans ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast h1)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)))
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
