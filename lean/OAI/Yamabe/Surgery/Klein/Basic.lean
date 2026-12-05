module

public import OAI.Yamabe.Surgery.Klein.BasicDefinitions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace OAI

/-! # Klein hexagon calculations -/

noncomputable section
namespace Yamabe.Surgery.Klein

open Real Equiv
open scoped ContDiff

local notation "I" => Fin 3
local notation "B" => ℝ × ℝ

section

/-! ## Linear coordinate identities -/

lemma q0 (x : B) : q 0 x = x.1 := rfl
lemma q1 (x : B) : q 1 x = x.2 := rfl
lemma q2 (x : B) : q 2 x = -x.1 - x.2 := rfl

public lemma q_zero (i : I) : q i 0 = 0 := by
  simp [q]

public lemma q_neg (i : I) (x : B) : q i (-x) = -q i x := by
  unfold q
  split_ifs <;> simp
  ring

public lemma q_add (i : I) (x y : B) : q i (x+y) = q i x + q i y := by
  unfold q
  split_ifs <;> simp
  ring

public lemma q_smul (i : I) (s : ℝ) (x : B) : q i (s • x) = s * q i x := by
  unfold q
  split_ifs <;> simp
  ring

public lemma q_sum (i : I) (x : B) : q i x + q (i+1) x + q (i-1) x = 0 := by
  fin_cases i <;> simp +decide [q]
  ring

public lemma q_ext {x y : B} (h : ∀ i, q i x = q i y) : x = y := by
  exact Prod.ext (h 0) (h 1)

lemma tri (i j : I) : j = i ∨ j = i+1 ∨ j = i-1 := by decide +revert

lemma qz_ext (i : I) {x y : B} (ha : q i x = q i y) (hb : z i x = z i y) :
    x = y := by
  apply q_ext
  intro j
  unfold z at hb
  rcases tri i j with h|h|h <;> rw [h] <;> linarith [q_sum i x, q_sum i y]

lemma q_fromEdgeCoords (i : I) (a b : ℝ) : q i (fromEdgeCoords i a b) = a := by
  fin_cases i <;> simp +decide [fromEdgeCoords, q]
  ring

lemma z_fromEdgeCoords (i : I) (a b : ℝ) : z i (fromEdgeCoords i a b) = b := by
  fin_cases i <;> simp +decide [z, fromEdgeCoords, q] <;> ring

public lemma continuous_q (i : I) : Continuous (q i) := by
  unfold q
  fin_cases i <;> simp +decide only [↓reduceIte] <;> fun_prop

def qL (i : I) : (ℝ × ℝ) →L[ℝ] ℝ where
  toFun := q i
  map_add' := q_add i
  map_smul' := q_smul i
  cont := continuous_q i

def zL (i : I) := qL (i+1) - qL (i-1)

def symL (σ : Perm I) := (qL (σ.symm 0)).prod (qL (σ.symm 1))

lemma dot_pair (i : I) (x y : B) :
    dot x y = q i x * q i y / 2 + z i x * z i y / 6 := by
  fin_cases i <;> simp +decide [dot, q, z] <;> ring

public lemma dot_coord (i : I) (x : B) : dot x x = q i x ^ 2 / 2 + z i x ^ 2 / 6 := by
  simpa only [sq] using dot_pair i x x

lemma det_pair (i : I) (u v : B) :
    det u v = (q i u * z i v - q i v * z i u)/2 := by
  fin_cases i <;> simp +decide [det, q, z] <;> ring

lemma dot_neg (u v : B) : dot (-u) (-v) = dot u v := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

lemma det_neg (u v : B) : det (-u) (-v) = det u v := by simp [det]

public lemma neg_mem_D (x : B) : -x ∈ D ↔ x ∈ D := by
  simp only [D, Set.mem_ofPred_eq, dot_neg]

lemma T_neg (x : B) : T (-x) = T x := by simp only [T, dot_neg]

lemma g_neg (x u v : B) : g (-x) (-u) (-v) = g x u v := by simp only [g,T_neg,dot_neg]
lemma area_neg (x u v : B) : area (-x) (-u) (-v) = area x u v := by simp only [area,T_neg,det_neg]

lemma perm_add (σ : Perm I) (i : I) :
    if σ 1 = σ 0 + 1 then
      σ (i+1) = σ i + 1 ∧ σ (i-1) = σ i - 1
    else
      σ (i+1) = σ i - 1 ∧ σ (i-1) = σ i + 1 := by
  decide +revert

lemma q_sum_perm (σ : Perm I) (x : B) : q (σ 0) x + q (σ 1) x + q (σ 2) x = 0 := by
  have h := perm_add σ 0
  rw [show (0:I)+1=1 by rfl, show (0:I)-1=2 by rfl] at h
  split at h <;> rw [h.1,h.2] <;> linarith [q_sum (σ 0) x]

public lemma q_sym' (σ : Perm I) (i : I) (x : B) : q i (sym σ x) = q (σ.symm i) x := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := tri 0 i
  rcases h with rfl|rfl|rfl
  · rfl
  · rfl
  · simp only [q2, sym]
    linarith [q_sum_perm σ.symm x]

public lemma q_sym (σ : Perm I) (i : I) (x : B) : q (σ i) (sym σ x) = q i x := by
  rw [q_sym', σ.symm_apply_apply]

public lemma sym_zero (σ : Perm I) : sym σ 0 = 0 := by
  exact (symL σ).map_zero

public lemma sym_neg (σ : Perm I) (x : B) : sym σ (-x) = -sym σ x := by
  exact (symL σ).map_neg _

public lemma sym_symm (σ : Perm I) (x : B) : sym σ (sym σ.symm x) = x := by
  exact q_ext (fun i => by rw [q_sym', q_sym])

public lemma symm_sym (σ : Perm I) (x : B) : sym σ.symm (sym σ x) = x := by
  exact sym_symm σ.symm x

lemma sg_cases (σ : Perm I) : sg σ = 1 ∨ sg σ = -1 := by unfold sg; split <;> simp

public lemma sg_symm (σ : Perm I) : sg σ.symm = sg σ := by
  have h : σ.symm 1 = σ.symm 0 + 1 ↔ σ 1 = σ 0 + 1 := by decide +revert
  simp only [sg,h]

lemma z_sym (σ : Perm I) (i : I) (x : B) :
    z (σ i) (sym σ x) = sg σ * z i x := by
  have h := perm_add σ i
  unfold z sg
  split at h <;> rw [← h.1,← h.2,q_sym,q_sym]
  · rw [ite_eq_left (by assumption),one_mul]
  · rw [ite_eq_right (by assumption)]
    ring

lemma dot_sym (σ : Perm I) (x y : B) : dot (sym σ x) (sym σ y) = dot x y := by
  rw [dot_pair (σ 0), dot_pair 0, q_sym, q_sym, z_sym, z_sym]
  rcases sg_cases σ with h|h <;> rw [h] <;> ring

lemma det_sym (σ : Perm I) (x y : B) : det (sym σ x) (sym σ y) = sg σ * det x y := by
  rw [det_pair (σ 0), det_pair 0, q_sym, q_sym, z_sym, z_sym]
  ring

public lemma sym_mem_D (σ : Perm I) (x : B) : sym σ x ∈ D ↔ x ∈ D := by
  simp only [D, Set.mem_ofPred_eq, dot_sym]

lemma T_sym (σ : Perm I) (x : B) : T (sym σ x) = T x := by simp only [T,dot_sym]

public lemma contDiff_sym (σ : Perm I) : ContDiff ℝ ∞ (sym σ) := by
  exact (symL σ).contDiff

lemma d_sym (σ : Perm I) (x u : B) : fderiv ℝ (sym σ) x u = sym σ u :=
  DFunLike.congr_fun ((symL σ).fderiv (x := x)) u

public lemma g_sym (σ : Perm I) (x u v : B) : g (sym σ x) (fderiv ℝ (sym σ) x u)
    (fderiv ℝ (sym σ) x v) = g x u v := by
  simp only [d_sym,g,dot_sym,T_sym]

public lemma area_sym (σ : Perm I) (x u v : B) : area (sym σ x) (fderiv ℝ (sym σ) x u)
    (fderiv ℝ (sym σ) x v) = sg σ * area x u v := by
  rw [d_sym,d_sym,area,area,T_sym,det_sym]
  ring

end

section

/-! ## Passing to the unit hyperboloid -/

lemma root2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
lemma root3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
lemma root6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)

public lemma width_pos : 0 < width := by
  unfold width
  norm_num

public lemma C_gt : 1 < C := by
  have h : 1/4 < arsinh (1 / √2) := by
    rw [← sinh_lt_sinh, sinh_arsinh, sinh_eq]
    have h : (1:ℝ)/2 < 1 / √2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [root2]
    linarith [exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num),
      add_one_le_exp (-(1/4))]
  unfold C
  linarith

public lemma C_pos : 0 < C := by
  exact lt_trans zero_lt_one C_gt

lemma dot_diff : ContDiff ℝ ∞ (fun x => dot x x) := by
  unfold dot
  fun_prop

public lemma isOpen_D : IsOpen D := by
  exact isOpen_lt dot_diff.continuous continuous_const

lemma dot_nonneg (x : B) : 0 ≤ dot x x := by
  rw [dot_coord 0]
  positivity

variable {x : B}

lemma rem_pos (h : x ∈ D) : 0 < 1 - dot x x := sub_pos.mpr h

public lemma T_pos {x : B} (h : x ∈ D) : 0 < T x := by
  have := rem_pos h
  unfold T
  positivity

lemma T_ge (h : x ∈ D) : 1 ≤ T x := by
  rw [T, one_le_div (sqrt_pos.mpr (rem_pos h)), sqrt_le_one]
  linarith [dot_nonneg x]

lemma T_sq (h : x ∈ D) : T x ^ 2 * (1 - dot x x) = 1 := by
  rw [T, div_pow, sq_sqrt (rem_pos h).le]
  field_simp [(rem_pos h).ne']

lemma H_pos (i : I) (h : x ∈ D) : 0 < H i x := by
  have d : dot x x < 1 := h
  rw [dot_coord i] at d
  have ha : 0 < 2 - q i x := by nlinarith
  have := T_pos h
  unfold H
  positivity

lemma H_sq (i : I) (h : x ∈ D) : H i x ^ 2 = 1 + S i x ^ 2 + Y i x ^ 2 := by
  have d := T_sq h
  rw [dot_coord i] at d
  unfold H S Y
  rw [div_pow,root2,div_pow,root6]
  linear_combination d

lemma reconstruct (i : I) (h : x ∈ D) : fromLorentz i (S i x) (H i x) (Y i x) = x := by
  have ht : √2 * H i x - S i x = T x := by
    unfold H S
    field_simp
    ring
  unfold fromLorentz
  rw [ht]
  dsimp only
  have tn := (T_pos h).ne'
  apply qz_ext i
  · rw [q_fromEdgeCoords,S]
    field_simp
    ring
  · rw [z_fromEdgeCoords,Y]
    field_simp

def Upper (s h y : ℝ) : Prop := 0 < h ∧ h^2 = 1 + s^2 + y^2

variable {s h y : ℝ}

lemma Upper.pos (up : Upper s h y) : 0 < √2 * h - s := by
  have : 1 ≤ √2 := by norm_num
  obtain ⟨hp,e⟩ := up
  have : s < h := by nlinarith
  nlinarith

lemma Upper.fromLorentz_ok (up : Upper s h y) (i : I) :
    fromLorentz i s h y ∈ D ∧ S i (fromLorentz i s h y) = s ∧
    H i (fromLorentz i s h y) = h ∧ Y i (fromLorentz i s h y) = y := by
  set x := fromLorentz i s h y
  let t := √2 * h - s
  have tp : 0 < t := up.pos
  have qa : q i x = 1 - s / t := q_fromEdgeCoords _ _ _
  have zb : z i x = √6 * y / t := z_fromEdgeCoords _ _ _
  have norm : t^2 * (1 - dot x x) = 1 := by
    rw [dot_coord i, qa, zb, div_pow, mul_pow, root6]
    field_simp
    dsimp [t]
    linear_combination 2 * up.2 + h^2 * root2
  have rem : 0 < 1 - dot x x := pos_of_mul_pos_right (norm.symm ▸ zero_lt_one) (sq_nonneg t)
  have hx : x ∈ D := sub_pos.mp rem
  have ts : T x ^ 2 = t ^ 2 := mul_right_cancel₀ rem.ne' ((T_sq hx).trans norm.symm)
  have tx : T x = t := by nlinarith [T_pos hx]
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [S,tx,qa]
    field_simp
    ring
  · rw [H,tx,qa]
    field_simp
    dsimp [t]
    ring
  · rw [Y,tx,zb]
    field_simp

def sf (w : B) := w.1 / C
def rad (w : B) := √(1 + sf w ^ 2)
def hf (w : B) := rad w * cosh (C*w.2)
def yf (w : B) := -rad w * sinh (C*w.2)

lemma rad_pos (w : B) : 0 < rad w := by unfold rad; positivity
lemma rad_sq (w : B) : rad w ^ 2 = 1 + sf w ^ 2 := sq_sqrt (by positivity)

lemma hf_upper (w : B) : Upper (sf w) (hf w) (yf w) := by
  constructor
  · exact mul_pos (rad_pos w) (cosh_pos _)
  · unfold hf yf
    linear_combination rad_sq w + rad w ^ 2 * cosh_sq_sub_sinh_sq (C*w.2)

public lemma fromCuff_mem_D (i : I) (w : B) : fromCuff i w ∈ D := by
  exact ((hf_upper w).fromLorentz_ok i).1

lemma S_fromCuff (i : I) (w : B) : S i (fromCuff i w) = sf w := ((hf_upper w).fromLorentz_ok i).2.1
lemma H_fromCuff (i : I) (w : B) : H i (fromCuff i w) = hf w := ((hf_upper w).fromLorentz_ok i).2.2.1
lemma Y_fromCuff (i : I) (w : B) : Y i (fromCuff i w) = yf w := ((hf_upper w).fromLorentz_ok i).2.2.2

public lemma toCuff_fromCuff (i : I) (w : B) : toCuff i (fromCuff i w) = w := by
  rw [toCuff, S_fromCuff, Y_fromCuff]
  have h : -yf w / rad w = sinh (C*w.2) := by
    unfold yf
    field_simp [(rad_pos w).ne']
  rw [← rad, h, arsinh_sinh, sf]
  congr 1 <;> field_simp [C_pos.ne']

public lemma fromCuff_toCuff (i : I) {x : B} (h : x ∈ D) : fromCuff i (toCuff i x) = x := by
  set w := toCuff i x
  have a : sf w = S i x := by
    change C * S i x / C = _
    field_simp [C_pos.ne']
  have ang : C*w.2 = arsinh (-Y i x / rad w) := by
    rw [rad,a]
    dsimp only [w, toCuff]
    field_simp [C_pos.ne']
  have b : yf w = Y i x := by
    rw [yf, ang, sinh_arsinh]
    field_simp [(rad_pos w).ne']
  have c : hf w = H i x := by
    have sq : hf w ^ 2 = H i x ^ 2 := by rw [(hf_upper w).2, H_sq i h, a,b]
    nlinarith [(hf_upper w).1, H_pos i h]
  change fromLorentz i (sf w) (hf w) (yf w) = x
  rw [a,b,c,reconstruct i h]

public lemma fromSeam_mem_D (i : I) (w : B) : fromSeam i w ∈ D := by
  exact (neg_mem_D _).mpr (fromCuff_mem_D i w)

public lemma fromSeam_toSeam (i : I) {x : B} (h : x ∈ D) : fromSeam i (toSeam i x) = x := by
  rw [fromSeam, toSeam, fromCuff_toCuff i ((neg_mem_D _).mpr h), neg_neg]

public lemma toSeam_fromSeam (i : I) (w : B) : toSeam i (fromSeam i w) = w := by
  rw [toSeam,fromSeam,neg_neg,toCuff_fromCuff]

public lemma toCuff_sym (σ : Perm I) (i : I) (x : B) : toCuff (σ i) (sym σ x) =
    ((toCuff i x).1, sg σ * (toCuff i x).2) := by
  simp only [toCuff,Y,S,T_sym,q_sym,z_sym]
  rcases sg_cases σ with a|a
  · simp [a]
  · rw [a]
    simp only [neg_mul, one_mul, mul_neg, neg_div, arsinh_neg, neg_neg]

public lemma toSeam_sym (σ : Perm I) (i : I) (x : B) : toSeam (σ i) (sym σ x) =
    ((toSeam i x).1, sg σ * (toSeam i x).2) := by
  rw [toSeam,toSeam,← sym_neg, toCuff_sym]

public lemma sym_fromCuff (σ : Perm I) (i : I) (w : B) : sym σ (fromCuff i w) = fromCuff (σ i)
    (w.1, sg σ * w.2) := by
  rw [← fromCuff_toCuff (σ i) ((sym_mem_D σ _).mpr (fromCuff_mem_D i w)), toCuff_sym,toCuff_fromCuff]

public lemma sym_fromSeam (σ : Perm I) (i : I) (w : B) : sym σ (fromSeam i w) = fromSeam (σ i)
    (w.1, sg σ * w.2) := by
  rw [fromSeam,sym_neg,sym_fromCuff,fromSeam]

public lemma sym_reflect (σ : Perm I) (i : I) (x : B) : sym σ (reflect i x) = reflect (σ i) (sym σ x) := by
  rw [reflect,reflect,sym_fromSeam, toSeam_sym]

/-! ## Smoothness -/

lemma smooth_T (d : x ∈ D) : ContDiffAt ℝ ∞ T x := by
  have r := rem_pos d
  exact contDiffAt_const.div ((contDiffAt_const.sub dot_diff.contDiffAt).sqrt r.ne')
    (sqrt_pos.mpr r).ne'

lemma smooth_S (i : I) (d : x ∈ D) : ContDiffAt ℝ ∞ (S i) x :=
  (smooth_T d).mul (contDiffAt_const.sub (qL i).contDiff.contDiffAt)

lemma smooth_H (i : I) (d : x ∈ D) : ContDiffAt ℝ ∞ (H i) x :=
  ((smooth_T d).mul (contDiffAt_const.sub (qL i).contDiff.contDiffAt)).div_const _

lemma smooth_Y (i : I) (d : x ∈ D) : ContDiffAt ℝ ∞ (Y i) x :=
  ((smooth_T d).mul (zL i).contDiff.contDiffAt).div_const _

public lemma contDiffAt_toCuff (i : I) {x : B} (h : x ∈ D) : ContDiffAt ℝ ∞ (toCuff i) x := by
  have s := smooth_S i h
  have y := smooth_Y i h
  have r : ContDiffAt ℝ ∞ (fun x => √(1 + S i x ^ 2)) x :=
    (contDiffAt_const.add (s.pow 2)).sqrt (by dsimp; positivity)
  exact (contDiffAt_const.mul s).prodMk
    ((y.neg.div r (by dsimp; positivity)).arsinh.div_const _)

public lemma contDiffAt_toSeam (i : I) {x : B} (h : x ∈ D) : ContDiffAt ℝ ∞ (toSeam i) x := by
  exact (contDiffAt_toCuff i ((neg_mem_D _).mpr h)).comp x contDiffAt_id.neg

lemma smooth_sf : ContDiff ℝ ∞ sf := by unfold sf; fun_prop

lemma smooth_rad : ContDiff ℝ ∞ rad :=
  (contDiff_const.add (smooth_sf.pow 2)).sqrt (fun x => by dsimp; positivity)

lemma smooth_hf : ContDiff ℝ ∞ hf := smooth_rad.mul (by fun_prop)
lemma smooth_yf : ContDiff ℝ ∞ yf := smooth_rad.neg.mul (by fun_prop)

lemma smooth_fromEdgeCoords (i : I) {a b : (ℝ × ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => fromEdgeCoords i (a x) (b x)) := by
  unfold fromEdgeCoords
  fin_cases i <;> simp +decide only [↓reduceIte] <;> fun_prop

public lemma contDiff_fromCuff (i : I) : ContDiff ℝ ∞ (fromCuff i) := by
  let t := fun w => √2 * hf w - sf w
  have ht : ContDiff ℝ ∞ t := (contDiff_const.mul smooth_hf).sub smooth_sf
  have tn : ∀ w, t w ≠ 0 := fun w => (hf_upper w).pos.ne'
  exact smooth_fromEdgeCoords i (contDiff_const.sub (smooth_sf.div ht tn))
    ((contDiff_const.mul smooth_yf).div ht tn)

public lemma contDiff_fromSeam (i : I) : ContDiff ℝ ∞ (fromSeam i) := by
  exact (contDiff_fromCuff i).neg

public lemma contDiffAt_reflect (i : I) {x : B} (h : x ∈ D) : ContDiffAt ℝ ∞ (reflect i) x := by
  have s := contDiffAt_toSeam i h
  exact (contDiff_fromSeam i).contDiffAt.comp x (s.fst.neg.prodMk s.snd)

end

section

/-! ## Edge formulas and reflections -/

lemma rad_mul (w : B) : √(w.1^2 + C^2) = C * rad w := by
  have c := C_pos
  have e : w.1^2 + C^2 = (C * rad w)^2 := by
    rw [mul_pow,rad_sq,sf]
    field_simp
    ring
  rw [e, sqrt_sq (mul_pos c (rad_pos w)).le]

lemma bd_form (p t : ℝ) :
    bd p t = √(p^2 + C^2) *
      (cosh (C*t) / √2 - √6 / 2 * sinh (C*t)) := by
  have a : C*(1/4-t) = arsinh (1 / √2) - C*t := by unfold C; ring
  have b : √(1 + (1 / √2)^2) = √6 / 2 := by
    rw [div_pow,root2]
    have : 1 + 1^2 / (2:ℝ) = (√6 / 2)^2 := by rw [div_pow,root6]; norm_num
    rw [this,sqrt_sq (by positivity)]
  rw [bd,a,sinh_sub,sinh_arsinh,cosh_arsinh,b]
  ring

lemma S_next (i : I) (x : B) :
    S (i+1) (-x) = H i x / √2 + √6 / 2 * Y i x := by
  rw [S,T_neg,q_neg,H,Y,z,div_div,← sq,root2]
  field_simp
  linear_combination T x * q_sum i x

lemma S_prev (i : I) (x : B) :
    S (i-1) (-x) = H i x / √2 - √6 / 2 * Y i x := by
  rw [S,T_neg,q_neg,H,Y,z,div_div,← sq,root2]
  field_simp
  linear_combination T x * q_sum i x

public lemma toSeam_fromCuff_next (i : I) (w : B) : (toSeam (i+1) (fromCuff i w)).1 = bd w.1 w.2 := by
  simp only [toSeam,toCuff]
  rw [S_next,H_fromCuff,Y_fromCuff,bd_form,rad_mul,hf,yf]
  ring

public lemma toSeam_fromCuff_prev (i : I) (w : B) : (toSeam (i-1) (fromCuff i w)).1 = bd w.1 (-w.2) := by
  simp only [toSeam,toCuff]
  rw [S_prev,H_fromCuff,Y_fromCuff,bd_form,rad_mul,hf,yf,mul_neg C,cosh_neg,sinh_neg]
  ring

public lemma toCuff_fromSeam_next (i : I) (w : B) : (toCuff (i+1) (fromSeam i w)).1 = bd w.1 w.2 := by
  exact toSeam_fromCuff_next i w

public lemma toCuff_fromSeam_prev (i : I) (w : B) : (toCuff (i-1) (fromSeam i w)).1 = bd w.1 (-w.2) := by
  exact toSeam_fromCuff_prev i w

public lemma bd_neg (p t : ℝ) : bd (-p) t = bd p t := by
  simp only [bd, neg_sq]

lemma bd_fac_pos (p : ℝ) : 0 < √(p^2+C^2) := by have := C_pos; positivity

public lemma bd_pos (p t : ℝ) : 0 < bd p t ↔ t < 1/4 := by
  rw [bd,mul_pos_iff_of_pos_left (bd_fac_pos p),sinh_pos_iff,
    mul_pos_iff_of_pos_left C_pos, sub_pos]

public lemma bd_nonneg (p t : ℝ) : 0 ≤ bd p t ↔ t ≤ 1/4 := by
  rw [bd,mul_nonneg_iff_of_pos_left (bd_fac_pos p),sinh_nonneg_iff,
    mul_nonneg_iff_of_pos_left C_pos, sub_nonneg]

public lemma bd_eq_zero (p t : ℝ) : bd p t = 0 ↔ t = 1/4 := by
  rw [le_antisymm_iff, ← not_lt, bd_pos, not_lt, bd_nonneg]
  exact (le_antisymm_iff.symm.trans eq_comm)

public lemma reflect_mem_D (i : I) (x : B) : reflect i x ∈ D := by
  exact fromSeam_mem_D _ _

public lemma reflect_fromSeam (i : I) (w : B) : reflect i (fromSeam i w) = fromSeam i (-w.1,w.2) := by
  rw [reflect,toSeam_fromSeam]

public lemma reflect_reflect (i : I) {x : B} (h : x ∈ D) : reflect i (reflect i x) = x := by
  rw [reflect,reflect,toSeam_fromSeam]
  simp only [neg_neg,Prod.mk.eta]
  exact fromSeam_toSeam i h

lemma bd_injective (p : ℝ) : Function.Injective (bd p) := by
  intro t u h
  have h1 := sinh_injective (mul_left_cancel₀ (bd_fac_pos p).ne' h)
  have h2 := mul_left_cancel₀ C_pos.ne' h1
  linarith

public lemma bd_eq_iff (p t q : ℝ) : bd p t = q ↔ t = 1/4 - Real.arsinh (q / Real.sqrt (p^2 + C^2)) / C := by
  have b := (bd_fac_pos p).ne'
  have inv : bd p (1/4 - arsinh (q / √(p^2 + C^2)) / C) = q := by
    rw [bd, sub_sub_cancel, mul_div_cancel₀ _ C_pos.ne', sinh_arsinh, mul_div_cancel₀ _ b]
  exact ⟨fun h => bd_injective p (h.trans inv.symm), fun e => e.symm ▸ inv⟩

lemma reflect_by_momenta (j i : I) (neigh : i = j+1 ∨ i = j-1)
    {x y : B} (hx : x ∈ D) (hy : y ∈ D)
    (p : -(toSeam j x).1 = (toSeam j y).1)
    (q : (toCuff i x).1 = (toCuff i y).1) :
    reflect j x = y := by
  have eq : (-(toSeam j x).1,(toSeam j x).2) = toSeam j y := by
    refine Prod.ext p (show (toSeam j x).2 = (toSeam j y).2 from ?_)
    rw [← fromSeam_toSeam j hx, ← fromSeam_toSeam j hy] at q
    rcases neigh with rfl|rfl
    · rw [toCuff_fromSeam_next,toCuff_fromSeam_next, ← p, bd_neg] at q
      exact bd_injective _ q
    · rw [toCuff_fromSeam_prev,toCuff_fromSeam_prev, ← p, bd_neg] at q
      exact neg_injective (bd_injective _ q)
  rw [reflect,eq,fromSeam_toSeam j hy]

lemma bd_flip (p t : ℝ) : -bd p t = bd p (1/2-t) := by
  rw [bd,bd,show 1/4 - (1/2-t) = -(1/4-t) by ring,mul_neg,sinh_neg,mul_neg]

public lemma reflect_fromCuff_next (i : I) (w : B) : reflect (i+1) (fromCuff i w) = fromCuff i
    (w.1,1/2-w.2) := by
  apply reflect_by_momenta _ i (by decide +revert) (fromCuff_mem_D _ _) (fromCuff_mem_D _ _)
  · rw [toSeam_fromCuff_next,toSeam_fromCuff_next, bd_flip]
  · rw [toCuff_fromCuff,toCuff_fromCuff]

public lemma reflect_fromCuff_prev (i : I) (w : B) : reflect (i-1) (fromCuff i w) = fromCuff i
    (w.1,-1/2-w.2) := by
  apply reflect_by_momenta _ i (by decide +revert) (fromCuff_mem_D _ _) (fromCuff_mem_D _ _)
  · rw [toSeam_fromCuff_prev,toSeam_fromCuff_prev, bd_flip]
    dsimp only
    ring_nf
  · rw [toCuff_fromCuff,toCuff_fromCuff]

/-! ## Narrow collars -/

public lemma toCuff_nonneg (i : I) {x : B} (h : x ∈ D) : 0 ≤ (toCuff i x).1 ↔ q i x ≤ 1 := by
  simp only [toCuff,S,mul_nonneg_iff_of_pos_left C_pos,
    mul_nonneg_iff_of_pos_left (T_pos h),sub_nonneg]

public lemma toSeam_nonneg (i : I) {x : B} (h : x ∈ D) : 0 ≤ (toSeam i x).1 ↔ -1 ≤ q i x := by
  rw [toSeam,toCuff_nonneg i ((neg_mem_D _).mpr h),q_neg, neg_le]

public lemma toCuff_zero (i : I) {x : B} (h : x ∈ D) : (toCuff i x).1 = 0 ↔ q i x = 1 := by
  simp only [toCuff,S,mul_eq_zero,C_pos.ne',(T_pos h).ne',false_or,sub_eq_zero]
  exact eq_comm

public lemma toSeam_zero (i : I) {x : B} (h : x ∈ D) : (toSeam i x).1 = 0 ↔ q i x = -1 := by
  rw [toSeam,toCuff_zero i ((neg_mem_D _).mpr h),q_neg,neg_eq_iff_eq_neg]

lemma q_big (i : I) {x : B} (hd : x ∈ D) (p : (toCuff i x).1 ≤ 1/4) : 3/4 < q i x := by
  simp only [toCuff,S, ← mul_assoc] at p
  have : 1 < C * T x := lt_of_lt_of_le C_gt (le_mul_of_one_le_right C_pos.le (T_ge hd))
  by_contra! h
  nlinarith

lemma q_lower (i : I) {x : B} (hd : x ∈ D) : -3/2 < q i x := by
  change dot x x < 1 at hd
  rw [dot_coord i] at hd
  nlinarith

public lemma toCuff_apart' {i : I} {x : B} (hd : x ∈ D) (h : (toCuff i x).1 < 1/4) : 1/4 <
    (toSeam i x).1 ∧ ∀ j ≠ i, 1/4 < (toCuff j x).1 := by
  have big := q_big i hd h.le
  constructor
  · by_contra! a
    have b := q_big i ((neg_mem_D _).mpr hd) a
    rw [q_neg] at b
    linarith
  · intro j hj
    by_contra! a
    have b := q_big j hd a
    rcases (tri i j).resolve_left hj with rfl|rfl <;>
      linarith [q_sum i x,q_lower (i+1) hd,q_lower (i-1) hd]

public lemma toSeam_apart' {i : I} {x : B} (hd : x ∈ D) (h : (toSeam i x).1 < 1/4) : 1/4 <
    (toCuff i x).1 ∧ ∀ j ≠ i, 1/4 < (toSeam j x).1 := by
  simpa only [toSeam,neg_neg] using
    toCuff_apart' (i := i) ((neg_mem_D _).mpr hd) h

public lemma toCuff_apart {i : I} {x : B} (hd : x ∈ D) (h : (toCuff i x).1 < width) : width <
    (toSeam i x).1 ∧ ∀ j ≠ i, width < (toCuff j x).1 := by
  have w : width < 1/4 := by unfold width; norm_num
  obtain ⟨a,b⟩ := toCuff_apart' hd (h.trans w)
  exact ⟨w.trans a, fun j e => w.trans (b j e)⟩

public lemma toSeam_apart {i : I} {x : B} (hd : x ∈ D) (h : (toSeam i x).1 < width) : width <
    (toCuff i x).1 ∧ ∀ j ≠ i, width < (toSeam j x).1 := by
  simpa only [toSeam,neg_neg] using
    toCuff_apart (i := i) ((neg_mem_D _).mpr hd) h

/-! ## Hexagon sets -/

public lemma zero_mem_hex : (0 : B) ∈ hex := by
  exact fun i => by rw [q_zero,abs_zero]; norm_num

public lemma convex_hex : Convex ℝ hex := by
  intro x hx y hy a b ha hb hab i
  rw [q_add,q_smul,q_smul,abs_le]
  obtain ⟨lx,ux⟩ := abs_le.mp (hx i)
  obtain ⟨ly,uy⟩ := abs_le.mp (hy i)
  constructor <;> nlinarith

public lemma isCompact_hex : IsCompact hex := by
  let c := Set.Icc (-1:ℝ) 1
  have hc : IsCompact c := isCompact_Icc
  have closed : IsClosed hex := by
    have eq : hex = ⋂ i, {x | |q i x| ≤ 1} := by ext; simp [hex]
    rw [eq]
    exact isClosed_iInter fun i => isClosed_le (continuous_q i).abs continuous_const
  exact (hc.prod hc).of_isClosed_subset closed fun x h =>
    ⟨abs_le.mp (h 0), abs_le.mp (h 1)⟩

lemma hex_bound_aux (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hab : |-a-b| ≤ 1) : a^2 + a*b + b^2 ≤ 1 := by
  rw [abs_le] at ha hb hab
  rcases le_total 0 (a*b) with hp|hp
  · nlinarith
  · rcases le_total 0 a with u|u <;> rcases le_total 0 b with v|v <;> nlinarith

lemma hex_inside : hex ⊆ D := by
  intro x h
  have b := hex_bound_aux x.1 x.2 (h 0) (h 1) (h 2)
  change dot x x < 1
  unfold dot
  linarith

public lemma hex_subset_half : hex ⊆ half := by
  intro x h
  have d := hex_inside h
  exact ⟨⟨d, fun i => lt_of_lt_of_le (neg_neg_of_pos width_pos)
    ((toCuff_nonneg i d).mpr (abs_le.mp (h i)).2)⟩, fun i => (abs_le.mp (h i)).1⟩

public lemma half_subset_collaredHexagon : half ⊆ collaredHexagon := by
  exact fun _ h => h.1

public lemma collaredHexagon_subset_D : collaredHexagon ⊆ D := by
  exact fun _ h => h.1

public lemma sym_mem_hex (σ : Perm I) (x : B) : sym σ x ∈ hex ↔ x ∈ hex := by
  simp only [hex,Set.mem_ofPred_eq]
  rw [← σ.forall_congr_right]
  simp only [q_sym]

public lemma sym_mem_collaredHexagon (σ : Perm I) (x : B) :
    sym σ x ∈ collaredHexagon ↔ x ∈ collaredHexagon := by
  simp only [collaredHexagon,Set.mem_ofPred_eq,sym_mem_D]
  rw [← σ.forall_congr_right]
  simp only [toCuff_sym]

public lemma sym_mem_half (σ : Perm I) (x : B) : sym σ x ∈ half ↔ x ∈ half := by
  simp only [half,Set.mem_ofPred_eq,sym_mem_collaredHexagon]
  rw [← σ.forall_congr_right]
  simp only [q_sym]

open Filter in
public lemma isOpen_collaredHexagon : IsOpen collaredHexagon := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have all : ∀ᶠ y in nhds x, ∀ i, -width < (toCuff i y).1 :=
    eventually_all.mpr fun i =>
      (contDiffAt_toCuff i hx.1).continuousAt.fst.eventually (lt_mem_nhds (hx.2 i))
  exact inter_mem (isOpen_D.mem_nhds hx.1) all

lemma fromCuff_tests (i : I) {w : B} (h : w.1 < width) (P : ℝ → Prop)
    (high : ∀ p, width < p → P p) :
    ((∀ j, P (toCuff j (fromCuff i w)).1) ↔ P w.1) ∧
    ((∀ j, P (toSeam j (fromCuff i w)).1) ↔ P (bd w.1 w.2) ∧ P (bd w.1 (-w.2))) := by
  obtain ⟨a,b⟩ := toCuff_apart (i := i) (fromCuff_mem_D i w) (by rwa [toCuff_fromCuff])
  refine ⟨⟨fun f => by simpa only [toCuff_fromCuff] using f i, ?_⟩, ?_⟩
  · intro f j
    by_cases e : j = i
    · rwa [e,toCuff_fromCuff]
    exact high _ (b j e)
  · rw [← toSeam_fromCuff_next i w, ← toSeam_fromCuff_prev i w]
    refine ⟨fun f => ⟨f _,f _⟩, ?_⟩
    intro f j
    rcases tri i j with rfl|rfl|rfl
    · exact high _ a
    · exact f.1
    · exact f.2

lemma fromCuff_bounds (i : I) {w : B} (h : w.1 < width) :
    ((∀ j, q j (fromCuff i w) ≤ 1) ↔ 0 ≤ w.1) ∧
    ((∀ j, -1 ≤ q j (fromCuff i w)) ↔ |w.2| ≤ 1/4) := by
  obtain ⟨a,b⟩ := fromCuff_tests i h (0 ≤ ·) (fun _ g => (width_pos.trans g).le)
  simp only [toCuff_nonneg _ (fromCuff_mem_D i w)] at a
  simp only [toSeam_nonneg _ (fromCuff_mem_D i w),bd_nonneg] at b
  rw [a,b,abs_le,neg_le]
  exact ⟨Iff.rfl,and_comm⟩

public lemma fromCuff_mem_collaredHexagon (i : I) {w : B} (h : w.1 < width) :
    fromCuff i w ∈ collaredHexagon ↔ -width < w.1 := by
  simp only [collaredHexagon,Set.mem_ofPred_eq,fromCuff_mem_D,true_and]
  exact (fromCuff_tests i h (-width < ·) (fun p g => by linarith [width_pos])).1

public lemma fromSeam_mem_collaredHexagon (i : I) {w : B} (h : w.1 < width) :
    fromSeam i w ∈ collaredHexagon ↔ -width < bd w.1 w.2 ∧ -width < bd w.1 (-w.2) := by
  simp only [collaredHexagon,Set.mem_ofPred_eq,fromSeam_mem_D,true_and]
  exact (fromCuff_tests i h (-width < ·) (fun p g => by linarith [width_pos])).2

public lemma fromCuff_mem_half (i : I) {w : B} (h : w.1 < width) :
    fromCuff i w ∈ half ↔ -width < w.1 ∧ |w.2| ≤ 1/4 := by
  simp only [half,Set.mem_ofPred_eq,fromCuff_mem_collaredHexagon i h,(fromCuff_bounds i h).2]

public lemma fromSeam_mem_half (i : I) {w : B} (h : w.1 < width) :
    fromSeam i w ∈ half ↔ 0 ≤ w.1 ∧ fromSeam i w ∈ collaredHexagon := by
  simp only [half,Set.mem_ofPred_eq,fromSeam,q_neg,neg_le_neg_iff,(fromCuff_bounds i h).1]
  exact and_comm

public lemma fromCuff_mem_hex (i : I) {w : B} (h : w.1 < width) :
    fromCuff i w ∈ hex ↔ 0 ≤ w.1 ∧ |w.2| ≤ 1/4 := by
  simp only [hex,Set.mem_ofPred_eq,abs_le,forall_and,(fromCuff_bounds i h).1,(fromCuff_bounds i h).2]
  exact and_comm

public lemma fromSeam_mem_hex (i : I) {w : B} (h : w.1 < width) :
    fromSeam i w ∈ hex ↔ 0 ≤ w.1 ∧ |w.2| ≤ 1/4 := by
  rw [← fromCuff_mem_hex i h]
  simp only [hex,Set.mem_ofPred_eq,fromSeam,q_neg,abs_neg]

end

section

/-!
The Klein-disk metric is induced by the Lorentz metric dS²+dY²−dH².
Oriented area is −dS∧dY/H. We compare these expressions computed in
the disk and in Fermi coordinates by testing on tangents to curves.
-/

def dT (x u : B) := T x ^ 3 * dot x u

def dS (i : I) (x u : B) := dT x u * (1 - q i x) + T x * -q i u
def dY (i : I) (x u : B) := (dT x u * z i x + T x * z i u) / √6
def dH (i : I) (x u : B) := (dT x u * (2 - q i x) + T x * -q i u) / √2

section
variable {x : ℝ → B} {u : B}

lemma der_fst (h : HasDerivAt x u 0) : HasDerivAt (fun t => (x t).1) u.1 0 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h

lemma der_snd (h : HasDerivAt x u 0) : HasDerivAt (fun t => (x t).2) u.2 0 :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h

lemma dot_der (h : HasDerivAt x u 0) :
    HasDerivAt (fun t => dot (x t) (x t)) (2 * dot (x 0) u) 0 := by
  have a := der_fst h
  have b := der_snd h
  have c := a.add b
  convert (((a.mul a).add (b.mul b)).add (c.mul c)).div_const 3 using 1 <;> try rfl
  simp only [dot, Pi.add_apply]
  ring

lemma T_der (h : HasDerivAt x u 0) (d : x 0 ∈ D) :
    HasDerivAt (fun t => T (x t)) (dT (x 0) u) 0 := by
  have rp := rem_pos d
  have b := ((dot_der h).const_sub 1).sqrt rp.ne'
  convert (hasDerivAt_const 0 (1:ℝ)).div b (sqrt_pos.mpr rp).ne' using 1 <;> try rfl
  simp only [dT,T]
  field_simp
  ring

lemma disk_der (h : HasDerivAt x u 0) (d : x 0 ∈ D) (i : I) :
    HasDerivAt (fun t => S i (x t)) (dS i (x 0) u) 0 ∧
    HasDerivAt (fun t => Y i (x t)) (dY i (x 0) u) 0 ∧
    HasDerivAt (fun t => H i (x t)) (dH i (x 0) u) 0 := by
  have dt := T_der h d
  have dq := (qL i).hasFDerivAt.comp_hasDerivAt 0 h
  have dz := (zL i).hasFDerivAt.comp_hasDerivAt 0 h
  exact ⟨dt.mul (dq.const_sub 1), (dt.mul dz).div_const _,
    (dt.mul (dq.const_sub 2)).div_const _⟩

end

lemma lorentz_inner (i : I) (x u v : B) (hx : x ∈ D) :
    g x u v = dS i x u * dS i x v + dY i x u * dY i x v - dH i x u * dH i x v := by
  calc
    _ = dT x u * dT x v * (dot x x - 1) +
        T x * (dT x u * dot x v + dT x v * dot x u) + T x ^ 2 * dot u v := by
      unfold g dT
      linear_combination (T x ^ 4 * dot x u * dot x v) * T_sq hx
    _ = _ := by
      unfold dS dY dH
      rw [div_mul_div_comm, ← sq, root6, div_mul_div_comm, ← sq, root2]
      simp only [dot_pair i]
      ring

lemma lorentz_area (i : I) (x u v : B) (hx : x ∈ D) :
    area x u v * H i x = dS i x v * dY i x u - dS i x u * dY i x v := by
  have roots : √3 * √2 = √6 := by rw [← sqrt_mul (by norm_num)]; norm_num
  rw [area, div_mul_eq_mul_div, H, div_mul_div_comm, roots]
  have h := T_sq hx
  rw [dot_coord i] at h
  rw [det_pair i]
  simp only [dS,dY,dT,dot_pair i]
  linear_combination (T x ^ 2 * (q i u * z i v - q i v * z i u) / √6) * h

def dr (w u : B) := sf w * sf u / rad w
def dy (w u : B) :=
  -dr w u * sinh (C*w.2) + -rad w * (cosh (C*w.2) * (C*u.2))
def dh (w u : B) :=
  dr w u * cosh (C*w.2) + rad w * (sinh (C*w.2) * (C*u.2))

lemma fermi_der {w : ℝ → B} {u : B} (h : HasDerivAt w u 0) :
    HasDerivAt (fun t => sf (w t)) (sf u) 0 ∧
    HasDerivAt (fun t => yf (w t)) (dy (w 0) u) 0 ∧
    HasDerivAt (fun t => hf (w t)) (dh (w 0) u) 0 := by
  have ds : HasDerivAt (fun t => sf (w t)) (sf u) 0 := (der_fst h).div_const C
  have da : HasDerivAt (fun t => rad (w t)) (dr (w 0) u) 0 := by
    convert ((ds.pow 2).const_add 1).sqrt (by dsimp; positivity) using 1 <;> try rfl
    simp [dr,rad]
    ring
  have dt := (der_snd h).const_mul C
  exact ⟨ds, da.neg.mul dt.sinh, da.mul dt.cosh⟩

lemma compare_der_aux (i : I) {w : ℝ → B} {u : B} (h : HasDerivAt w u 0) :
    let x := fromCuff i (w 0)
    let v := fderiv ℝ (fromCuff i) (w 0) u
    dS i x v = sf u ∧ dY i x v = dy (w 0) u ∧ dH i x v = dh (w 0) u := by
  have dx := (((contDiff_fromCuff i).differentiable (by simp) (w 0)).hasFDerivAt).comp_hasDerivAt 0 h
  obtain ⟨a,b,c⟩ := disk_der dx (fromCuff_mem_D _ _) i
  simp only [Function.comp_apply, S_fromCuff,Y_fromCuff,H_fromCuff] at a b c
  obtain ⟨d,e,f⟩ := fermi_der h
  exact ⟨a.unique d, b.unique e, c.unique f⟩

lemma compare_der (i : I) (w u : B) :
    dS i (fromCuff i w) (fderiv ℝ (fromCuff i) w u) = sf u ∧
    dY i (fromCuff i w) (fderiv ℝ (fromCuff i) w u) = dy w u ∧
    dH i (fromCuff i w) (fderiv ℝ (fromCuff i) w u) = dh w u := by
  have h : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add w)
  simpa only [zero_smul,add_zero] using compare_der_aux i h

public lemma area_fromCuff (i : I) (w u v : B) : area (fromCuff i w) (fderiv ℝ (fromCuff i) w u)
    (fderiv ℝ (fromCuff i) w v) = det u v := by
  have hx := fromCuff_mem_D i w
  obtain ⟨a,b,_⟩ := compare_der i w u
  obtain ⟨d,e,_⟩ := compare_der i w v
  apply mul_right_cancel₀ (H_pos i hx).ne'
  rw [lorentz_area i _ _ _ hx,a,b,d,e,H_fromCuff]
  unfold dy dr sf det hf
  field_simp [C_pos.ne', (rad_pos w).ne']
  ring

lemma radial_inner (w u v : B) :
    sf u * sf v - dr w u * dr w v = u.1 * v.1 / (C^2 * rad w ^ 2) := by
  calc
    _ = sf u * sf v * (rad w ^ 2 - sf w ^ 2) / rad w ^ 2 := by
      unfold dr
      field_simp [(rad_pos w).ne']
    _ = _ := by
      rw [show rad w ^ 2 - sf w ^ 2 = 1 by rw [rad_sq]; ring, sf,sf]
      ring

public lemma g_fromCuff (i : I) (w u v : B) : g (fromCuff i w) (fderiv ℝ (fromCuff i) w u)
    (fderiv ℝ (fromCuff i) w v) = u.1*v.1 / (w.1^2+C^2) + (w.1^2+C^2)*u.2*v.2 := by
  obtain ⟨a,b,c⟩ := compare_der i w u
  obtain ⟨d,e,f⟩ := compare_der i w v
  have r : w.1^2+C^2 = C^2 * rad w ^ 2 := by
    rw [← mul_pow, ← rad_mul, sq_sqrt (by positivity)]
  rw [lorentz_inner i _ _ _ (fromCuff_mem_D _ _), a,b,c,d,e,f,r, ← radial_inner]
  unfold dy dh
  linear_combination (C^2 * rad w ^ 2 * u.2 * v.2 - dr w u * dr w v) *
    cosh_sq_sub_sinh_sq (C*w.2)

lemma d_fromSeam (i : I) (w u : B) :
    fderiv ℝ (fromSeam i) w u = -fderiv ℝ (fromCuff i) w u := by
  unfold fromSeam
  rw [fderiv_fun_neg]
  rfl

public lemma g_fromSeam (i : I) (w u v : B) : g (fromSeam i w) (fderiv ℝ (fromSeam i) w u)
    (fderiv ℝ (fromSeam i) w v) = u.1*v.1 / (w.1^2+C^2) + (w.1^2+C^2)*u.2*v.2 := by
  rw [d_fromSeam,d_fromSeam,fromSeam,g_neg,g_fromCuff]

public lemma area_fromSeam (i : I) (w u v : B) : area (fromSeam i w) (fderiv ℝ (fromSeam i) w u)
    (fderiv ℝ (fromSeam i) w v) = det u v := by
  rw [d_fromSeam,d_fromSeam,fromSeam,area_neg,area_fromCuff]

/-! ## Reflections are orientation reversing isometries -/

lemma diff_fromSeam (i : I) (w : B) : DifferentiableAt ℝ (fromSeam i) w :=
  (contDiff_fromSeam i).differentiable (by simp) w

lemma d_inv (i : I) {x : B} (hx : x ∈ D) (u : B) :
    fderiv ℝ (fromSeam i) (toSeam i x) (fderiv ℝ (toSeam i) x u) = u := by
  have eq : Filter.EventuallyEq (nhds x) (fromSeam i ∘ toSeam i) id :=
    Filter.eventually_of_mem (isOpen_D.mem_nhds hx) (fun _ h => fromSeam_toSeam i h)
  have d := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (diff_fromSeam _ _) ((contDiffAt_toSeam i hx).differentiableAt (by simp)),
    fderiv_id] at d
  exact DFunLike.congr_fun d u

def flipL := (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma d_reflect (i : I) {x : B} (hx : x ∈ D) (u : B) :
    fderiv ℝ (reflect i) x u =
      fderiv ℝ (fromSeam i) (flipL (toSeam i x)) (flipL (fderiv ℝ (toSeam i) x u)) := by
  have dt := ((contDiffAt_toSeam i hx).differentiableAt (by simp)).hasFDerivAt
  have d := (diff_fromSeam i _).hasFDerivAt.comp x (flipL.hasFDerivAt.comp x dt)
  exact DFunLike.congr_fun d.fderiv u

lemma flipL_apply (w : B) : flipL w = (-w.1,w.2) := rfl

public lemma g_reflect (i : I) {x : B} (h : x ∈ D) (u v : B) : g (reflect i x)
    (fderiv ℝ (reflect i) x u) (fderiv ℝ (reflect i) x v) = g x u v := by
  let a := fderiv ℝ (toSeam i) x u
  let b := fderiv ℝ (toSeam i) x v
  have orig := g_fromSeam i (toSeam i x) (fderiv ℝ (toSeam i) x u) (fderiv ℝ (toSeam i) x v)
  rw [fromSeam_toSeam i h,d_inv i h,d_inv i h] at orig
  rw [orig,d_reflect i h,d_reflect i h]
  change g (fromSeam i (flipL (toSeam i x))) (fderiv ℝ (fromSeam i) _ (flipL a))
    (fderiv ℝ (fromSeam i) _ (flipL b)) = _
  rw [g_fromSeam]
  simp only [flipL_apply,neg_mul_neg,neg_sq]
  rfl

public lemma area_reflect (i : I) {x : B} (h : x ∈ D) (u v : B) : area (reflect i x)
    (fderiv ℝ (reflect i) x u) (fderiv ℝ (reflect i) x v) = -area x u v := by
  have orig := area_fromSeam i (toSeam i x) (fderiv ℝ (toSeam i) x u) (fderiv ℝ (toSeam i) x v)
  rw [fromSeam_toSeam i h,d_inv i h,d_inv i h] at orig
  rw [orig,d_reflect i h,d_reflect i h,
    show reflect i x = fromSeam i (flipL (toSeam i x)) by rfl,area_fromSeam]
  simp only [det,flipL_apply]
  ring

end

end Yamabe.Surgery.Klein

end

end OAI
