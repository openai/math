module

public import OAI.NumberTheory.Langlands.Search.Tile.Measurements

/-!
# Deterministic parameters for the run

We choose variances (later, from a particular geometric schedule), but
all candidate counts are fixed in advance. We target a fraction `wind`
of the nominal minimum information `lo * bank` per lane, with slack
of order 1/k. `dry` is the zero-variance prototype used only to refer to
types/counts and budgets (never as a valid run).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology Wald

section
variable {g n : ℕ}

/-- Common slack. -/
def eps (k : ℕ) : ℝ := 1 / (k+8)
def wind (k : ℕ) : ℝ := 1 - 7 * eps k

lemma eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity

lemma eps_lt (k : ℕ) : eps k < 1 / 7 :=
  one_div_lt_one_div_of_lt (by norm_num) (by linarith)

lemma eps_one (k : ℕ) : eps k < 1 := (eps_lt k).trans (by norm_num)

lemma wind_pos (k : ℕ) : 0 < wind k := by unfold wind; linarith [eps_lt k]

def bank (p : Cfg g n) (a : Ax g) := p.K a / (strata n * T g n)

lemma bank_pos {p : Cfg g n} (hp : 0 < p.c) (a) : 0 < bank p a :=
  div_pos (p.K_pos hp a) (mul_pos (strata_pos _) (T_pos' ..))

def factor (k : ℕ) := wind k * lo k / eps k
lemma factor_pos (k : ℕ) : 0 < factor k := div_pos (mul_pos (wind_pos k) (lo_pos k)) (eps_pos k)

def stack (p : Cfg g n) (k : ℕ) (a : Ax g) := ⌊factor k * bank p a⌋₊

lemma stack_le {p : Cfg g n} (hp : 0 < p.c) (k a) :
    stack p k a ≤ factor k * bank p a :=
  Nat.floor_le (mul_pos (factor_pos k) (bank_pos hp a)).le

def dry (p : Cfg g n) (z : ℝ) (k : ℕ) : Run g n k where
  L := stack p k
  v := 0
  ε := eps k
  z := z + eps k

def Kits.run {k} (K : Kits g n k) (p : Cfg g n) (z : ℝ) : Run g n k :=
  {dry p z k with v := K.var}

end

namespace Asym

variable {I : Type} (d : Setup I)
local notation "limF" => d.W.f
local notation "g" => d.g
local notation "N[" w "]" => d.n (w).2
local notation "b[" w "]" => (B N[w] : ℝ)
local notation "t[" w "]" => (T g N[w] : ℝ)
local notation "m[" w "]" => (M g N[w] : ℝ)

lemma degStrata : d.Deg (fun w => strata N[w]) 3 :=
  (d.degN.pow 3).adjust (by norm_num)

lemma degBank (a : Ax g) :
    d.Deg (fun w => bank (d.cfg w) a) (100 * (g+1 : ℝ) + if a=0 then 5 else 1) :=
  ((d.degK a).div ((degStrata d).mul d.degT)).adjust (by split <;> ring)

lemma bank_large (a : Ax g) : Tendsto (fun w => bank (d.cfg w) a) limF atTop :=
  (degBank d a).large (by split <;> positivity)

lemma stack_ratio (k : ℕ) (a : Ax g) :
    Tendsto (fun w => stack (d.cfg w) k a / bank (d.cfg w) a) limF (𝓝 (factor k)) := by
  have l := ((bank_large d a).inv_tendsto_atTop.const_sub (factor k))
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun w => ?_) (fun w => ?_)
  · have hp := bank_pos (p := d.cfg w) d.c_pos a
    change factor k - (bank (d.cfg w) a)⁻¹ ≤ _
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne', sub_le_iff_le_add]
    exact (Nat.lt_floor_add_one _).le
  · exact (div_le_iff₀ (bank_pos d.c_pos a)).mpr (stack_le d.c_pos k a)

lemma stack_pos (k : ℕ) : ∀ᶠ w in limF, ∀ a, 0 < stack (d.cfg w) k a := by
  refine eventually_all.mpr fun a => ?_
  filter_upwards [(stack_ratio d k a).eventually (lt_mem_nhds (factor_pos k))] with w hw
  exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (bank_pos d.c_pos a)).mp hw)

private lemma scales_large' (a : Ax g) : Tendsto (fun w => (d.cfg w).s a) limF atTop :=
  tendsto_atTop_mono (fun w => Nat.cast_le.mpr
    (le_self_pow₀ (B_pos N[w]) (by positivity))) d.B_top

private lemma seat_ratio (a : Ax g) :
    Tendsto (fun w => bank (d.cfg w) a * t[w] / copies g N[w] a) limF (𝓝 0) := by
  have hs := scales_large' d a
  let c : ℝ := (g+3)/2
  by_cases h : a=0
  · subst a
    have z := (tendsto_const_nhds (x := c/d.c)).div_atTop
      ((tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp hs)
    refine z.congr fun w => ?_
    simp only [Function.comp_apply, bank, Cfg.K, strata, Cfg.v, ite_eq_left, Cfg.δ, Cfg.y0,
      Setup.cfg_c, copies, c]
    push_cast
    have := (d.cfg w).s_pos 0
    have := d.c_pos
    have := T_pos' g N[w]
    have := N_pos' N[w]
    field_simp
  · refine ((tendsto_const_nhds (x := c)).div_atTop hs).congr fun w => ?_
    simp only [bank, Cfg.K, strata, Cfg.v, ite_eq_right h, copies, c]
    push_cast
    have := (d.cfg w).s_pos a
    have := T_pos' g N[w]
    have := N_pos' N[w]
    field_simp

lemma seat_space (k : ℕ) :
    ∀ᶠ w in limF, ∀ a, (k+1) * T g N[w] * (stack (d.cfg w) k a + 1) + 1 ≤ copies g N[w] a := by
  refine eventually_all.mpr fun a => ?_
  have t := ((stack_ratio d k a).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (bank_large d a))).mul (seat_ratio d a)
  have t' := t.const_mul ((k:ℝ) + 1)
  rw [mul_zero, mul_zero] at t'
  filter_upwards [t'.eventually (gt_mem_nhds zero_lt_one)] with w h
  have hp := bank_pos (p := d.cfg w) d.c_pos a
  have cp := copies_pos g N[w] a
  change _ < 1 at h
  have q : (k+1 : ℝ) * t[w] * (stack (d.cfg w) k a + 1 : ℝ) < copies g N[w] a := by
    rw [← div_lt_one (by exact_mod_cast cp)]
    refine lt_of_eq_of_lt ?_ h
    rw [← add_div]
    field_simp
  exact Nat.succ_le_of_lt (by exact_mod_cast q)

lemma paints_room (k : ℕ) : ∀ᶠ w in limF, Paints.Room g N[w] k := by
  filter_upwards [seat_space d k] with w h a
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _).trans (h a)

end Asym
end OAI.NumberTheory.Langlands.Search.Tile
