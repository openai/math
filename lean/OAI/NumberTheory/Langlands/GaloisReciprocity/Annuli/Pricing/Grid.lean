module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalCore

/-!
# Periodic price grids
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing

open Sweep

structure Grid (p : ℕ) where
  m : ℕ
  width : 0 < m
  price : ℤ → ℝ
  pos : ∀ i, 0 < price i
  strict : StrictMono price
  rat : ∀ i, RatDepth (price i)
  shift : ∀ i k, price (i + k * m) = p ^ k * price i
  init : price 0 = 1
  r : ℝ
  gt : 1 < r
  bound : ∀ i, price (i + 1) ≤ price i * r

namespace Grid

variable {p : ℕ} (g : Grid p)

lemma rp : 0 < g.r := zero_lt_one.trans g.gt

lemma cycle (i) : g.price (i + g.m) = p * g.price i := by simpa using g.shift i 1

lemma lap : g.price g.m = p := by simpa [g.init] using g.cycle 0

include g in lemma pgt : 1 < (p:ℝ) := by rw [←g.init, ←g.lap]; exact g.strict (by exact_mod_cast g.width)

include g in lemma pp : 0 < (p:ℝ) := zero_lt_one.trans g.pgt

lemma years (k : ℤ) : g.price (k * g.m) = p ^ k := by simpa [g.init] using g.shift 0 k

lemma cover {x : ℝ} (hx : 0 < x) : ∃ i, x ∈ Set.Ioc (g.price i) (g.price (i + 1)) := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow hx g.pgt
  rw [←g.years] at h1 h2
  obtain ⟨i, h, k⟩ := Int.exists_greatest_of_bdd (P:=fun i => g.price i < x)
    ⟨_, fun i hi => (g.strict.lt_iff_lt.mp (hi.trans_le h2)).le⟩ ⟨_, h1⟩
  exact ⟨i, h, le_of_not_gt (fun hg => not_le_of_gt (by omega) (k _ hg))⟩

lemma wide : 0 < (g.m:ℤ) := by exact_mod_cast g.width

abbrev Piece := ↥(Set.Ico 0 (g.m:ℤ))

def res (j : ℤ) : g.Piece :=
  ⟨j % g.m, Int.emod_nonneg _ g.wide.ne', Int.emod_lt_of_pos _ g.wide⟩

lemma res_eq (j) : (g.res j : ℤ) + j / g.m * g.m = j :=
  (by rw [mul_comm]; exact Int.emod_add_mul_ediv j _)

lemma res_shift (i : g.Piece) (k : ℤ) : g.res (i.val + k * g.m) = i :=
  Subtype.ext ((Int.add_mul_emod_self_right ..).trans (Int.emod_eq_of_lt i.prop.1 i.prop.2))

lemma res_price (j) : g.price j = p ^ (j / (g.m:ℤ)) * g.price (g.res j) := by rw [←g.shift, g.res_eq]

lemma piece_le (i : g.Piece) : 1 ≤ g.price i := g.init ▸ g.strict.monotone i.prop.1

def depth (d : ℕ) (i : g.Piece) := d * g.price i

lemma depth_rat (d i) : RatDepth (g.depth d i) := (RatDepth.natCast _).mul (g.rat _)

lemma depth_le (d : ℕ) (i) : (d:ℝ) ≤ g.depth d i := le_mul_of_one_le_right (by positivity) (g.piece_le _)

lemma calibrate {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    ∃ (i : g.Piece) (k : ℤ), g.depth d i * x * p ^ k ∈
      Set.Icc (1 / g.r ^ 3) (1 / g.r ^ 2) := by
  have := g.rp
  obtain ⟨j, h1, h2⟩ := g.cover (show 0 < (1 / g.r ^ 2) / ((d:ℝ) * x) by positivity)
  refine ⟨g.res j, j / g.m, ?_⟩
  have e : g.depth d (g.res j) * x * p ^ (j / (g.m:ℤ)) = g.price j * (d * x) := by
    nth_rw 1 [g.res_price j]
    unfold depth
    ring
  rw [e]
  rw [lt_div_iff₀ (by positivity)] at h1
  replace h2 := h2.trans (g.bound j)
  rw [div_le_iff₀ (by positivity)] at h2
  refine ⟨?_, h1.le⟩
  rw [pow_succ, ← div_div]
  rw [div_le_iff₀ g.rp]
  exact h2.trans_eq (by ring)

end Grid

lemma make_grid (p : ℕ) (hp : 1 < (p:ℝ)) {r : ℝ} (hr : 1 < r) :
    ∃ g : Grid p, g.r = r := by
  have pp := zero_lt_one.trans hp
  obtain ⟨m, hm⟩ := exists_nat_gt (((p:ℝ) - 1) / (r - 1))
  have mp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have mz : 0 < (m:ℤ) := by exact_mod_cast mp
  let t := ((p:ℝ) - 1) / m
  have tp : 0 < t := by unfold t; positivity
  have tr : t ≤ r - 1 := by
    rw [div_lt_iff₀ (by linarith)] at hm
    rw [show t = _ from rfl, div_le_iff₀ mp]
    linarith
  let a (i : ℤ) := 1 + t * i
  let f (j : ℤ) := (p:ℝ) ^ (j / (m:ℤ)) * a (j%m)
  have s j k : f (j + k * m) = p ^ k * f j := by
    simp only [f, Int.add_mul_ediv_right _ _ mz.ne', Int.add_mul_emod_self_right,
      zpow_add₀ pp.ne']
    ring
  have init : f 0 = 1 := by simp [f, a]
  have loc {i} (h : 0 ≤ i) (k : i ≤ (m:ℤ)) : f i = a i := by
    rcases lt_or_eq_of_le k with l | rfl
    · simp [f, Int.ediv_eq_zero_of_lt h l, Int.emod_eq_of_lt h l]
    · have e := s 0 1
      simp [init] at e
      simp [e, a, t, mp.ne']
  have all (j) : 0 < f j ∧ f j < f (j + 1) ∧ f (j + 1) ≤ f j * r := by
    obtain ⟨i, k, ip, il, rfl⟩ : ∃ i k, 0 ≤ i ∧ i < (m:ℤ) ∧ i + k * m = j :=
      ⟨_, _, Int.emod_nonneg _ mz.ne', Int.emod_lt_of_pos _ mz,
        by rw [mul_comm]; exact Int.emod_add_mul_ediv ..⟩
    have kp : 0 < (p:ℝ) ^ k := by positivity
    have ge : 1 ≤ a i := le_add_of_nonneg_right (by positivity)
    have e : a (i + 1) = a i + t := by unfold a; push_cast; ring
    rw [add_right_comm i _ 1, s, s, loc ip il.le, loc (by omega) (by omega),
      mul_assoc, mul_lt_mul_iff_right₀ kp, mul_le_mul_iff_right₀ kp, e]
    exact ⟨mul_pos kp (zero_lt_one.trans_le ge), by linarith,
      by nlinarith⟩
  refine ⟨⟨m, by exact_mod_cast mz, f, fun i => (all i).1,
    strictMono_int_of_lt_succ (fun i => (all i).2.1), ?_, s, init, r, hr, fun i => (all i).2.2⟩, rfl⟩
  intro j
  exact ⟨(p:ℚ) ^ (j / (m:ℤ)) * (1 + ((p:ℚ) - 1) / m * ((j%(m:ℤ)):ℤ)), by push_cast; rfl⟩

namespace Grid

variable {p : ℕ} (g : Grid p)

def gap (j) := g.price (j + 1) - g.price j

lemma rise (j) : g.price j < g.price (j + 1) := g.strict (by omega)

lemma gap_pos (j) : 0 < g.gap j := sub_pos.mpr (g.rise _)

/-- Number of price steps from the piece, in one period (both ends included). -/
abbrev Step := ↥(Set.Icc 0 (g.m:ℤ))

def start : g.Step := ⟨0, le_rfl, g.wide.le⟩
def stop : g.Step := ⟨g.m, g.wide.le, le_rfl⟩

def mid (i : g.Piece) := (g.price i + g.price (i.val + 1)) / 2

variable (i : g.Piece)

lemma left : g.price i < g.mid i := by unfold mid; linarith [g.rise i]
lemma right : g.mid i < g.price (i.val + 1) := by unfold mid; linarith [g.rise i]
lemma mid_pos : 0 < g.mid i := (g.pos _).trans (g.left _)

/-- Normalized angular slope at a step. -/
def angle (d : g.Step) := g.price (i.val + d.val) / g.mid i

lemma angle_rat (d) : RatDepth (g.angle i d) :=
  (g.rat _).div (((g.rat _).add (g.rat _)).div ⟨2, by norm_num⟩)
lemma angle_pos (d) : 0 < g.angle i d := div_pos (g.pos _) (g.mid_pos _)
lemma angle_strict : StrictMono (g.angle i) :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (g.mid_pos _)).mpr
    (g.strict (add_lt_add_right (Subtype.coe_lt_coe.mpr h) _))

lemma angle_init : g.angle i g.start = g.price i / g.mid i := by simp [angle, start]

lemma seam : g.angle i g.stop = p * g.angle i g.start := by
  rw [g.angle_init, angle, stop, g.cycle, mul_div_assoc]

lemma start_low : g.angle i g.start < 1 :=
  (g.angle_init i).trans_lt ((div_lt_one (g.mid_pos _)).mpr (g.left _))

lemma start_close : 1 ≤ g.angle i g.start * g.r := by
  rw [g.angle_init, div_mul_eq_mul_div, one_le_div (g.mid_pos _)]
  exact (g.right _).le.trans (g.bound _)

lemma high {d} (h : d ≠ g.start) : 1 < g.angle i d := by
  have hd : 1 ≤ d.val := by
    have : d.val ≠ 0 := fun e => h (Subtype.ext e)
    have := d.prop.1
    omega
  exact (one_lt_div (g.mid_pos i)).mpr ((g.right i).trans_le (g.strict.monotone (by omega)))

lemma domain (d) : g.angle i d ∈ Set.Ioo (1 / (p:ℝ)) p := by
  have hi := g.high i (show g.stop ≠ g.start from fun e => g.wide.ne' (congrArg Subtype.val e))
  have lo := g.start_low i
  rw [g.seam] at hi
  constructor
  · refine lt_of_lt_of_le ((div_lt_iff₀' g.pp).mpr hi) ((g.angle_strict i).monotone d.prop.1)
  · refine lt_of_le_of_lt ((g.angle_strict i).monotone (show d ≤ g.stop from d.prop.2)) ?_
    rw [g.seam]
    exact mul_lt_of_lt_one_right g.pp lo

def factor (k : ℤ) := (p:ℝ) ^ (k + 1) / g.mid i

lemma factor_pos (k) : 0 < g.factor i k := div_pos (zpow_pos g.pp _) (g.mid_pos i)

def idx (d : g.Step) (a : ℤ) : ℤ := (i.val + d.val) + a * g.m

lemma angular (k : ℤ) (d a) : p ^ (k + 1 + a) * g.angle i d =
    g.factor i k * g.price (g.idx i d a) := by
  rw [angle, idx, g.shift, factor, zpow_add₀ g.pp.ne']; ring

lemma edge (j : ℤ) : ∃ d e a, g.idx i d a = j ∧ g.idx i e a = j + 1 ∧ e.val = d.val + 1 := by
  have h := g.res_eq (j - i)
  have lo := (g.res (j - i)).prop.1
  have hi := (g.res (j - i)).prop.2
  refine ⟨⟨_, lo, hi.le⟩, ⟨(g.res (j - i)).val + 1, by omega, by omega⟩,
    (j - i) / g.m, ?_, ?_, rfl⟩ <;> simp only [idx] <;> omega

lemma cross (a) : g.res (g.idx i g.start a) = i := by simp [idx, start, g.res_shift]

/-- Unroll a function with matching ends. -/
lemma unroll {X : Type} (f : g.Step → ℤ → X)
    (h : ∀ a, f g.stop a = f g.start (a + 1)) :
    ∃ u : ℤ → X, ∀ d a, u (g.idx i d a) = f d a := by
  refine ⟨fun j => f ⟨_, (g.res (j - i)).prop.1, (g.res (j - i)).prop.2.le⟩
    ((j - i) / g.m), ?_⟩
  intro d a
  dsimp only
  rw [show g.idx i d a - i.val = d.val + a * g.m by unfold idx; omega,
    Int.add_mul_ediv_right _ _ g.wide.ne']
  rcases lt_or_eq_of_le d.prop.2 with l | e
  · rw [Int.ediv_eq_zero_of_lt d.prop.1 l, zero_add]
    refine congrArg (fun d => f d a) (Subtype.ext ?_)
    exact (Int.add_mul_emod_self_right ..).trans (Int.emod_eq_of_lt d.prop.1 l)
  · have ed : d = g.stop := Subtype.ext e
    rw [e, Int.ediv_self g.wide.ne', add_comm 1, ed, h]
    refine congrArg (fun d => f d (a + 1)) (Subtype.ext ?_)
    exact (Int.add_mul_emod_self_right ..).trans Int.emod_self

lemma gap_res (j) :
    g.gap (g.res j) / g.price (g.res j) = g.gap j / g.price j := by
  conv_rhs => rw [←g.res_eq j]
  rw [gap, gap, add_right_comm (g.res j).val, g.shift, g.shift, ←mul_sub,
    mul_div_mul_left _ _ (zpow_pos g.pp _).ne']

end Grid

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing
