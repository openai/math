module

public import OAI.NumberTheory.Langlands.Search.WindowFacts
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Degrees of search parameters

Along the nested scale limit of a search setup, we say `x` has degree `a`
if it's eventually positive and `log x / log N` converges to `a`. Some
operations and degrees of common parameters. For strict degrees the
resulting eventual inequalities are often one-liners, e.g.
```
(d.degΛ.pow 2).lt (d.degT.pow 2) (by push_cast; linarith)
```
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Search.Setup

open Filter Topology Real

variable {I : Type} (d : Setup I)

structure Deg (x : d.Ω → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ w in d.W.f, 0 < x w
  log : Tendsto (fun w => log (x w) / log (N (d.n w.2))) d.W.f (𝓝 a)

theorem log_N (n : ℕ) : log (N n) = (B n : ℝ) * log 2 := by
  rw [N_eq, Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem log_N_pos (n : ℕ) : 0 < log (N n) := by
  rw [log_N]
  exact mul_pos (B_pos' _) (log_pos (by norm_num))

private theorem B_tends : Tendsto (fun n => (B n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_mono
    (show id ≤ B from fun n => (n_lt_B n).le) tendsto_id

theorem B_top : Tendsto (fun w => (B (d.n w.2) : ℝ)) d.W.f atTop :=
  B_tends.comp d.W_n_top

theorem log_N_top : Tendsto (fun w => log (N (d.n w.2))) d.W.f atTop := by
  simp_rw [log_N]
  exact d.B_top.atTop_mul_const (log_pos (by norm_num))

theorem degConst {c : ℝ} (hc : 0 < c) : d.Deg (fun _ => c) 0 :=
  ⟨Eventually.of_forall (fun _ => hc), tendsto_const_nhds.div_atTop d.log_N_top⟩

theorem degOne : d.Deg (fun _ => 1) 0 := d.degConst one_pos

theorem degTwo : d.Deg (fun _ => 2) 0 := d.degConst zero_lt_two

variable {d} {x y : d.Ω → ℝ} {a b : ℝ}

namespace Deg

theorem adjust (hx : d.Deg x a) (h : a = b) : d.Deg x b := h ▸ hx

theorem congr (hx : d.Deg x a) (h : x =ᶠ[d.W.f] y) : d.Deg y a :=
  ⟨(hx.pos.and h).mono fun _ ⟨hp, he⟩ => he ▸ hp,
    hx.log.congr' <| h.mono fun _ he => by rw [he]⟩

theorem lt (hx : d.Deg x a) (hy : d.Deg y b) (h : a < b) :
    ∀ᶠ w in d.W.f, x w < y w := by
  filter_upwards [hx.pos, hy.pos, hx.log.eventually_lt hy.log h] with w px py cmp
  exact (log_lt_log_iff px py).mp ((div_lt_div_iff_of_pos_right (log_N_pos _)).mp cmp)

theorem le (hx : d.Deg x a) (hy : d.Deg y b) (h : a < b) :
    ∀ᶠ w in d.W.f, x w ≤ y w := (hx.lt hy h).mono fun _ hw => hw.le

theorem small (hx : d.Deg x a) (h : a < 0) : Tendsto x d.W.f (𝓝 0) :=
  tendsto_order.2 ⟨fun _ hl => hx.pos.mono (fun _ => hl.trans),
    fun _ hu => hx.lt (d.degConst hu) h⟩

theorem large (hx : d.Deg x a) (h : 0 < a) : Tendsto x d.W.f atTop := by
  refine tendsto_atTop.2 fun c => ?_
  rcases lt_or_ge 0 c with hp | hp
  · exact (d.degConst hp).le hx h
  · exact hx.pos.mono fun _ hw => hp.trans hw.le

theorem mul (hx : d.Deg x a) (hy : d.Deg y b) :
    d.Deg (fun w => x w * y w) (a+b) := by
  constructor
  · exact (hx.pos.and hy.pos).mono fun _ ⟨px, py⟩ => mul_pos px py
  · apply (hx.log.add hy.log).congr'
    filter_upwards [hx.pos, hy.pos] with w px py
    rw [log_mul px.ne' py.ne', add_div]

theorem div (hx : d.Deg x a) (hy : d.Deg y b) :
    d.Deg (fun w => x w / y w) (a-b) := by
  constructor
  · exact (hx.pos.and hy.pos).mono fun _ ⟨px, py⟩ => div_pos px py
  · apply (hx.log.sub hy.log).congr'
    filter_upwards [hx.pos, hy.pos] with w px py
    rw [log_div px.ne' py.ne', sub_div]

theorem inv (hx : d.Deg x a) : d.Deg (fun w => (x w)⁻¹) (-a) := by
  simpa only [one_div, zero_sub] using d.degOne.div hx

theorem rpow (hx : d.Deg x a) (r : ℝ) : d.Deg (fun w => x w ^ r) (r*a) := by
  refine ⟨hx.pos.mono (fun _ h => rpow_pos_of_pos h _), (hx.log.const_mul r).congr' ?_⟩
  filter_upwards [hx.pos] with w px
  rw [log_rpow px, mul_div_assoc]

theorem sqrt (hx : d.Deg x a) : d.Deg (fun w => √(x w)) (a/2) := by
  simp_rw [sqrt_eq_rpow]
  exact (hx.rpow _).adjust (by ring)

theorem pow (hx : d.Deg x a) (n : ℕ) : d.Deg (fun w => x w ^ n) (n*a) := by
  simpa only [rpow_natCast] using hx.rpow n

theorem squeeze (hx : d.Deg x a) (hy : d.Deg y a)
    {z : d.Ω → ℝ} (h : ∀ᶠ w in d.W.f, x w ≤ z w ∧ z w ≤ y w) :
    d.Deg z a := by
  have both := hx.pos.and h
  refine ⟨both.mono (fun _ hh => hh.1.trans_le hh.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hx.log hy.log ?_ ?_⟩
  · exact both.mono fun _ ⟨px, h₁, _⟩ =>
      div_le_div_of_nonneg_right (log_le_log px h₁) (log_N_pos _).le
  · exact both.mono fun _ ⟨px, h₁, h₂⟩ =>
      div_le_div_of_nonneg_right (log_le_log (px.trans_le h₁) h₂) (log_N_pos _).le

theorem max (hx : d.Deg x a) (hy : d.Deg y b) :
    d.Deg (fun w => max (x w) (y w)) (max a b) := by
  refine ⟨hx.pos.mono (fun _ hw => hw.trans_le (le_max_left ..)), (hx.log.max hy.log).congr' ?_⟩
  filter_upwards [hx.pos, hy.pos] with w px py
  rcases le_total (x w) (y w) with h | h
  · rw [max_eq_right h]
    exact max_eq_right (div_le_div_of_nonneg_right (log_le_log px h) (log_N_pos _).le)
  · rw [max_eq_left h]
    exact max_eq_left (div_le_div_of_nonneg_right (log_le_log py h) (log_N_pos _).le)

theorem add (hx : d.Deg x a) (hy : d.Deg y b) :
    d.Deg (fun w => x w + y w) (Max.max a b) := by
  refine (hx.max hy).squeeze ((d.degTwo.mul (hx.max hy)).adjust (zero_add _)) ?_
  filter_upwards [hx.pos, hy.pos] with w px py
  rw [two_mul, max_le_iff]
  exact ⟨⟨le_add_of_nonneg_right py.le, le_add_of_nonneg_left px.le⟩,
    add_le_add (le_max_left ..) (le_max_right ..)⟩

theorem sub (hx : d.Deg x a) (hy : d.Deg y b) (h : b < a) :
    d.Deg (fun w => x w - y w) a := by
  have half := (hx.div d.degTwo).adjust (sub_zero _)
  refine half.squeeze hx ?_
  filter_upwards [hy.pos, hy.le half h] with w py cmp
  exact ⟨by linarith, sub_le_self _ py.le⟩

end Deg

variable (d)

theorem degProd {α : Type*} {f : α → d.Ω → ℝ} {a : α → ℝ}
    (s : Finset α) (h : ∀ i ∈ s, d.Deg (f i) (a i)) :
    d.Deg (fun w => ∏ i ∈ s, f i w) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.degOne
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degN : d.Deg (fun w => N (d.n w.2)) 1 := by
  refine ⟨Eventually.of_forall fun _ => N_pos' _, ?_⟩
  exact tendsto_const_nhds.congr fun _ => (div_self (log_N_pos _).ne').symm

private theorem logB :
    Tendsto (fun n => log (B n) / log (N n)) atTop (𝓝 0) := by
  simp_rw [log_N, ← div_div]
  have h : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa only [rpow_one] using isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)
      |>.tendsto_div_nhds_zero
  simpa only [Function.comp_def, zero_div] using (h.comp B_tends).div_const (log 2)

theorem degB : d.Deg (fun w => B (d.n w.2)) 0 :=
  ⟨Eventually.of_forall fun _ => B_pos' _, logB.comp d.W_n_top⟩

theorem degT :
    d.Deg (fun w => T d.g (d.n w.2)) (100 * (d.g + 1 : ℝ)) := by
  simp_rw [T_eq, Nat.cast_pow]
  exact (d.degN.pow _).adjust (by push_cast; ring)

theorem degScale (i : Ax d.g) :
    d.Deg (fun w => (d.cfg w).s i) 0 := by
  refine ⟨Eventually.of_forall fun w => (d.cfg w).s_pos i, ?_⟩
  simp only [Cfg.s, scale, cfg_j, Nat.cast_pow, log_pow, mul_div_assoc]
  intro s hs
  apply d.eventually_W.mpr
  refine Eventually.of_forall fun j => ?_
  have h := (logB.comp d.n_top).const_mul ((10 * (j i + 1) : ℕ) : ℝ)
  rw [mul_zero] at h
  exact h.eventually hs

theorem degδ : d.Deg (fun w => (d.cfg w).δ) (-2) :=
  ((d.degScale _).div (d.degN.pow 2)).adjust (by norm_num)

theorem degY0 : d.Deg (fun w => (d.cfg w).y0) (-6) :=
  (((d.degConst d.c_pos).mul (d.degScale _)).div (d.degN.pow 6)).adjust (by norm_num)

theorem degV (i : Ax d.g) : d.Deg (fun w => (d.cfg w).v i)
    (if i = 0 then -8 else -4) := by
  unfold Cfg.v
  split
  · exact (d.degδ.mul d.degY0).adjust (by norm_num)
  · exact ((d.degScale _).div (d.degN.pow 4)).adjust (by norm_num)

theorem degM : d.Deg (fun w => (d.cfg w).m) (-4*(d.g+2:ℝ)) := by
  refine ((d.degProd Finset.univ (fun i _ => d.degV i)).div
    (d.degConst (Nat.cast_pos.mpr (Nat.factorial_pos _)))).adjust ?_
  simp [Fin.sum_univ_succ]
  ring

theorem degσ : d.Deg (fun w => (d.cfg w).σ) (-2*(d.g+2:ℝ)) :=
  ((d.degTwo.mul d.degM).div (d.degConst (by positivity))).sqrt.adjust (by ring)

theorem degΛ : d.Deg (fun w => (d.cfg w).Λ) (98*d.g+96:ℝ) :=
  ((d.degT.mul d.degM).div d.degσ).adjust (by ring)

theorem degK (i : Ax d.g) :
    d.Deg (fun w => (d.cfg w).K i) (200*(d.g+1:ℝ) + if i = 0 then 8 else 4) :=
  (((d.degConst (by positivity)).mul (d.degT.pow 2)).div
    (d.degTwo.mul (d.degV i))).adjust (by push_cast; split <;> ring)

theorem degLab (i : Ax d.g) :
    d.Deg (fun w => Fintype.card (Lab d.g (d.n w.2) i))
      (200*(d.g+1:ℝ) + if i = 0 then 8 else 4) := by
  simp_rw [Lab_card, copies]
  split <;> push_cast
  · exact ((d.degN.pow 3).mul ((d.degN.pow 5).mul
      (d.degT.pow 2))).adjust (by push_cast; ring)
  · exact ((d.degN.pow 3).mul (d.degN.mul (d.degT.pow 2))).adjust (by push_cast; ring)

theorem degWin :
    d.Deg (fun w => Fintype.card (Win d.g (d.n w.2))) (200*(d.g+1:ℝ)) := by
  refine ((d.degT.pow 2).adjust (by push_cast; ring)).squeeze
    (((d.degB.pow 8).mul (d.degT.pow 2)).adjust (by push_cast; ring)) ?_
  filter_upwards [d.B_top.eventually (eventually_ge_atTop 3)] with w hw
  constructor
  · have h : 3 ≤ B (d.n w.2) := by exact_mod_cast hw
    rw [win_card, ticks]
    norm_cast
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt (by
      have : 0 < B (d.n w.2) - 2 := by omega
      have : 0 < B (d.n w.2) - 1 := by omega
      positivity))
  · exact_mod_cast win_card_le d.g (d.n w.2)

variable {d}

/-- A common envelope much larger than any finite degree. -/
theorem Deg.le_exp_B_sq {x : d.Ω → ℝ} {a} (hx : d.Deg x a) :
    ∀ᶠ w in d.W.f, x w ≤ exp ((B (d.n w.2) : ℝ)^2) := by
  filter_upwards [hx.pos, hx.log.eventually (gt_mem_nhds (show a < a+1 by simp)),
    d.B_top.eventually (eventually_ge_atTop ((a+1)*Real.log 2))] with w px h h'
  apply (log_le_iff_le_exp px).mp
  refine ((div_lt_iff₀ (log_N_pos _)).mp h).le.trans ?_
  rw [log_N, sq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (B_pos' _).le

end OAI.NumberTheory.Langlands.Search.Setup
