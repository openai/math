module

public import OAI.NumberTheory.Langlands.Search.Tile.Plan

/-!
# Margins in the lane test

Budget control on the kit yields a uniform estimate of information in
each lane. We arrange enough slack both for end deviations (to ensure
testing the true candidate before running out of turns) and for possible
overshoots on a single step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology Wald

section
variable {g n k : ℕ}

private def lowerRate (g n : ℕ) : ℝ :=
  (fullSecond g * (g+3) - faceError g n) / (second g n * (g+3))
private def upperRate (g n : ℕ) : ℝ :=
  (fullSecond g * (g+3)) / (second g n * (g+3))

variable {L : Type} [CompleteLattice L] [Ranked L]
  {K : Kits g n k} {w : World g n L} {p : Cfg g n}

private lemma earnings (h : K.Tuned w p) (hf : Fine g n) (hu : K.Flush)
    (s : Win g n) (a : Ax g) (i) :
    turns g n * K.var s.1 a i ∈
      Set.Icc (2 * bank p a * lo k * lowerRate g n) (2 * bank p a * hi k * upperRate g n) := by
  have rd : K.Ready w.c := h.kit
  obtain ⟨l,u⟩ := rd.income hu hf.second_pos s a i
  rw [h.vol, face_target g] at l u
  have := T_pos' g n
  have := strata_pos n
  have := p.v_pos h.c_pos a
  have := hf.second_pos
  constructor
  · rw [bank, Cfg.K, lowerRate, turns, Nat.cast_pow]
    field_simp
    linear_combination l
  · rw [bank, Cfg.K, upperRate, turns, Nat.cast_pow]
    field_simp
    linear_combination u

private lemma margin_aux (k : ℕ) {R L : ℕ} {v b r : ℝ}
    (hb : 0 ≤ b) (hr : 0 < r) (hR : 0 < R)
    (hL : L ≤ factor k * r)
    (lv : 2 * r * lo k * (1 - eps k) ≤ R * v)
    (uv : R * v ≤ 2 * r * hi k * 2)
    (h1 : b * Real.sqrt (2 * r * hi k * 2) ≤ eps k * lo k * r)
    (h2 : b * Real.sqrt ((2 * r * hi k * 2) / R) ≤ eps k ^ 2 / 2)
    (h3 : (2 * r * hi k * 2) / R ≤ eps k ^ 2) :
    Margin (eps k) v b R L := by
  have e := eps_pos k
  have l := lo_pos k
  have d : 0 < 1 - eps k := sub_pos.mpr (eps_one k)
  have pR : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have p : 0 < v :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lv) pR.le
  refine ⟨p, ?_, ?_⟩
  · refine ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt uv) hb).trans h1).trans ?_
    have pos : 0 < 1/2 - 2 * eps k := by linarith only [eps_lt k]
    have u := mul_le_mul_of_nonneg_left hL e.le
    rw [factor, ← mul_assoc, mul_div_cancel₀ _ e.ne', wind] at u
    have h0 : 0 ≤ (eps k + 4 * eps k ^ 2) * lo k * r := by positivity
    rw [drift]
    linarith only [mul_le_mul_of_nonneg_left lv pos.le, u, h0]
  · have u := (le_div_iff₀' pR).mpr uv
    refine ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt u) hb).trans h2).trans ?_
    rw [drift]
    linarith only [u.trans h3, mul_pos e p]

end

/-- Margins, valid uniformly in any such kit. -/
def Margins {g n : ℕ} (p : Cfg g n) (k : ℕ) : Prop :=
  ∀ {L : Type} [CompleteLattice L] [Ranked L] {K : Kits g n k} {w : World g n L},
  K.Tuned w p → Fine g n → K.Flush → ∀ b a i,
    Margin (eps k) (K.var b a i) (B n) (turns g n) (stack p k a)

namespace Asym

variable {I : Type} (d : Setup I)
local notation "limF" => d.W.f
local notation "g" => d.g
local notation "N[" w "]" => d.n (w).2
local notation "b[" w "]" => (B N[w] : ℝ)
local notation "t[" w "]" => (T g N[w] : ℝ)
local notation "m[" w "]" => (M g N[w] : ℝ)

lemma margins (k : ℕ) : ∀ᶠ w in limF, Margins (d.cfg w) k := by
  have de := d.degConst (eps_pos k)
  have dh := d.degConst (hi_pos k)
  have dl := d.degConst (lo_pos k)
  have dr : d.Deg (fun w => turns g N[w]) (2 * (100 * (g+1 : ℝ))) := by
    simp_rw [turns, Nat.cast_pow]
    exact (d.degT.pow 2).adjust (by norm_num)
  have lRate : Tendsto (fun w => lowerRate g N[w]) limF (𝓝 1) := by
    have hd := fullSecond_pos g
    have hz : fullSecond g * (g+3) ≠ 0 := by positivity
    have t := ((faceError_lim d).const_sub (fullSecond g * (g+3))).div
      ((second_lim d).mul_const _) hz
    rwa [sub_zero, div_self hz] at t
  have uRate : Tendsto (fun w => upperRate g N[w]) limF (𝓝 1) := by
    have hd := fullSecond_pos g
    have hz : fullSecond g * (g+3) ≠ 0 := by positivity
    have t := (tendsto_const_nhds (x := fullSecond g * (g+3))).div
      ((second_lim d).mul_const _) hz
    rwa [div_self hz] at t
  have : (0:ℝ) ≤ g := by positivity
  have dx (a) := ((d.degTwo.mul (degBank d a)).mul dh).mul d.degTwo
  filter_upwards [lRate.eventually (le_mem_nhds (show 1 - eps k < 1 by linarith [eps_pos k])),
    uRate.eventually (ge_mem_nhds one_lt_two), d.W_n_top.eventually (eventually_ge_atTop 2),
    eventually_all.mpr (fun a => (d.degB.mul (dx a).sqrt).le
      ((de.mul dl).mul (degBank d a)) (by split <;> linarith)),
    eventually_all.mpr (fun a => (d.degB.mul ((dx a).div dr).sqrt).le
      ((de.pow 2).div d.degTwo) (by split <;> linarith)),
    eventually_all.mpr (fun a => ((dx a).div dr).le (de.pow 2) (by split <;> linarith))]
    with w hl hu hn h1 h2 h3
  intro L _ _ K W h hf flushed b a i
  have s : 1 < B N[w] := lt_of_lt_of_le (by decide : 1 < 2)
    (hn.trans (n_lt_B _).le)
  have pair := earnings h hf flushed (b, ⟨0,ticks_pos _ s⟩) a i
  have hp := bank_pos h.c_pos a
  have := lo_pos k
  have := hi_pos k
  exact margin_aux k (B_pos' _).le hp (turns_pos ..) (stack_le h.c_pos k a)
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans pair.1)
    (pair.2.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    (h1 a) (h2 a) (h3 a)

end Asym
end OAI.NumberTheory.Langlands.Search.Tile
