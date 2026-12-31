module

public import OAI.NumberTheory.Langlands.Search.Tile.Certify
public import OAI.NumberTheory.Langlands.Search.Setup.Degrees
public import OAI.NumberTheory.Langlands.Search.Tile.Income

/-! Asymptotics of pixel measurements and tolerances. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology Wald

/-- Mean occupancy of sampled simplex. -/
def fullMean (g : ℕ) : ℝ := 1 / (g+2).factorial
def fullSecond (g : ℕ) : ℝ := 2 / (g+3).factorial

lemma fullMean_pos (g : ℕ) : 0 < fullMean g :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma fullSecond_pos (g : ℕ) : 0 < fullSecond g :=
  div_pos zero_lt_two (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma face_target (g : ℕ) : 2 / ((g+2).factorial : ℝ) = fullSecond g * (g+3) := by
  have e : ((g+3).factorial : ℝ) = (g+3 : ℝ) * ((g+2).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [fullSecond, e]
  field_simp

namespace Asym

variable {I : Type} (d : Setup I)
local notation "limF" => d.W.f
local notation "g" => d.g
local notation "N[" w "]" => d.n (w).2
local notation "b[" w "]" => (B N[w] : ℝ)
local notation "t[" w "]" => (T g N[w] : ℝ)
local notation "m[" w "]" => (M g N[w] : ℝ)

lemma degFine : d.Deg (fun w => m[w]) (4000 * (g+1 : ℝ)) := by
  simp_rw [M_eq, Nat.cast_pow]
  exact (d.degT.pow 40).adjust (by push_cast; ring)

lemma mesh_top : Tendsto (fun w => m[w]) limF atTop :=
  (degFine d).large (by positivity)

lemma ticks_top : Tendsto (fun w => t[w]) limF atTop :=
  d.degT.large (by positivity)

lemma mean_lim :
    Tendsto (fun w => mean g N[w]) limF (𝓝 (fullMean g)) := by
  have h := (tendsto_const_nhds (x := fullMean g)).sub
    ((tendsto_const_nhds (x := (g:ℝ)+1)).div_atTop (mesh_top d))
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun w => sub_le_iff_le_add.mpr (mean_est _ _).2) (fun w => (mean_est _ _).1)

lemma second_lim :
    Tendsto (fun w => second g N[w]) limF (𝓝 (fullSecond g)) := by
  have h := (tendsto_const_nhds (x := fullSecond g)).sub
    ((tendsto_const_nhds (x := (g:ℝ)+1)).div_atTop (mesh_top d))
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun w => sub_le_iff_le_add.mpr (second_est _ _).2) (fun w => (second_est _ _).1)

lemma sigmaRatio_lim :
    Tendsto (fun w => sigmaRatio g N[w]) limF (𝓝 1) := by
  have h := (((second_lim d).mul_const ((g+3).factorial : ℝ)).div_const 2).sqrt
  have : fullSecond g * (g+3).factorial / 2 = 1 := by
    rw [fullSecond, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    norm_num
  rwa [this, Real.sqrt_one] at h

lemma forecastRatio_lim :
    Tendsto (fun w => forecastRatio g N[w]) limF (𝓝 1) := by
  have h := ((sigmaRatio_lim d).mul_const (2 / (g+3 : ℝ))).mul
    ((mean_lim d).div (second_lim d) (fullSecond_pos _).ne')
  have hs := fullSecond_pos g
  have e : fullMean g = fullSecond g * (g+3 : ℝ) / 2 := by
    rw [fullMean, ← face_target]
    ring
  have : 1 * (2 / (g+3 : ℝ)) * (fullMean g / fullSecond g) = 1 := by
    rw [e]
    field_simp
  rwa [this] at h

lemma faceError_lim : Tendsto (fun w => faceError g N[w]) limF (𝓝 0) := by
  have c (x : ℝ) := (tendsto_const_nhds (x := x)).div_atTop d.B_top
  unfold faceError
  simpa using ((tendsto_const_nhds (x := (g:ℝ))).div_atTop (mesh_top d)).add
    (((c ((g:ℝ)+2)).add (c 2)).const_mul 2)

private lemma fine : ∀ᶠ w in limF, Fine g N[w] := by
  have a : Tendsto (fun w => 2 / ((g+2).factorial : ℝ) - g / m[w] - 2 / b[w])
      limF (𝓝 (fullSecond g * (g+3))) := by
    simpa only [sub_zero, face_target] using
      ((tendsto_const_nhds (x := fullSecond g * (g+3))).sub
        ((tendsto_const_nhds (x := (g:ℝ))).div_atTop (mesh_top d))).sub
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop d.B_top)
  filter_upwards [(second_lim d).eventually (lt_mem_nhds (fullSecond_pos g)),
    (second_lim d).eventually_lt a (lt_mul_of_one_lt_right (fullSecond_pos g)
      (by linarith)),
    (d.degTwo.mul (d.degB.pow 4)).le d.degT (by linarith)] with w hs hle ht
  change 0 < second _ _ at hs
  refine ⟨hs, ?_⟩
  have hb := B_pos' N[w]
  have p : 1 / b[w] ≤ pilotFrac g N[w] := by
    rw [pilotFrac, le_div_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left hle.le (by positivity)).trans
      (pilotSecond_lower g N[w])
  calc
    _ ≤ t[w] * (1 / b[w]) * (1 / b[w]^2) := by
      field_simp
      exact ht
    _ ≤ _ := by gcongr

private lemma tiny :
    ∀ᶠ w in limF, 2 * t[w]^2 * (1 - sigmaRatio g N[w]) ≤ 1 / t[w]^10 := by
  let f : ℝ := (g+3).factorial
  have hf : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  filter_upwards [fine d, ((d.degConst (show 0 < ((g:ℝ)+1)*f by positivity)).mul
    (d.degT.pow 12)).le (degFine d) (by push_cast; linarith)] with w hw h
  have hs := second_est g N[w]
  have hp := hw.second_pos
  have hb : 1 - sigmaRatio g N[w] ≤ (g+1 : ℝ)/m[w]*f/2 := by
    have h1 : second g N[w] * f / 2 ≤ 1 := by
      have a := (le_div_iff₀ hf).mp hs.1
      linarith only [a]
    have h2 : second g N[w] * f / 2 ≤ sigmaRatio g N[w] :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (by positivity) h1)
    have h3 := (div_le_iff₀ hf).mp hs.2
    linarith only [h2,h3]
  have := T_pos' g N[w]
  have := M_pos' g N[w]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  field_simp
  linarith only [h]

lemma tolerance (a u : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in limF, Tolerance g N[w] a u ε := by
  have b (v : ℝ) : ∀ᶠ w in limF, (forecastRatio g N[w]-1)*v < ε := by
    have z := ((forecastRatio_lim d).sub_const 1).mul_const v
    rw [sub_self, zero_mul] at z
    have e := z.eventually (gt_mem_nhds he)
    exact e
  filter_upwards [fine d, tiny d, (mean_lim d).eventually (lt_mem_nhds (fullMean_pos _)),
    b a, b u] with w hf ht hm ha hu
  refine ⟨hf,hm,ht,fun x hx => ?_⟩
  rw [add_comm, ← sub_le_iff_le_add, ← sub_one_mul]
  rcases le_total 0 (forecastRatio g N[w]-1) with h|h
  · exact (mul_le_mul_of_nonneg_left hx.2 h).trans hu.le
  · exact (mul_le_mul_of_nonpos_left hx.1 h).trans ha.le

end Asym
end OAI.NumberTheory.Langlands.Search.Tile
