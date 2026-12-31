module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Salary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Signed

/-! # Two invariants from the signed comparison -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contract

open Entangle Filter Gram

def bill (β : ℝ) (σ : Bool) (p : Pay) : ℝ :=
  p (x σ) * p (y σ) - β * p (z σ)^2

lemma dummy_eq (g : Mat3) : read3 g dummy = 0 := by simp [read3_apply,dummy]

private lemma reads_x (g : Mat3) (σ : Bool) :
    read3 g (x σ) = if σ then g 1 else g 0 := by
  cases σ <;> simp [read3_apply,x,u,axis,probe,Matrix.vecMulVec_apply]

lemma bill_eq (β : ℝ) (σ : Bool) (g : Mat3) :
    bill β σ (read3 g) = lo^2 * form β g := by
  have Y : y σ = lo^2 • x (!σ) := probe_smul ..
  have Z : read3 g (z σ) = lo * g 2 := by
    cases σ <;> simp [z,read3_apply,mix_apply,u,v,axis,Matrix.vecMulVec_apply] <;> left <;> ring
  rw [bill,Y,map_smul,reads_x,reads_x,Z,form,smul_eq_mul]
  cases σ <;> simp <;> ring

variable (β : ℝ) (σ : Bool) (n : ℕ) (g T : Mat3) (h : ℝ)

def net : Mat3 := g - h • inv3 (shift3 (signed σ n) T)
def coef : Pay := read3 (inv3 (shift3 (signed σ n) T))

def W := weight (signed σ n) T

lemma net_read (X) :
    read3 (net σ n g T h) X = read3 g X - h * coef σ n T X := by
  simp [net,coef,read3_apply]
  ring

def err := (1-β)*(T 2)^2 / W σ n T

/-- Weighted first moment on a fixed axis. -/
def wage := W σ n T * read3 (net σ n g T h) (x false)

/-- Excess relative to salaryCost, pointwise. -/
def excess := W σ n T * form β (net σ n g T h) - (n:ℝ)^2 * form β g

private lemma net_eq : net σ n g T h =
    g + (h / W σ n T) • adj3 (shift3 (signed σ n) T) := by
  rw [net,inv3,W,weight,div_neg,neg_smul, ← mul_smul,div_eq_mul_inv,sub_eq_add_neg]

lemma wage_eq (hp : 0 < W σ n T) : wage σ n g T h =
    W σ n T * g 0 + h * (T 1 - signed σ n) := by
  rw [wage,reads_x,net_eq]
  simp [adj3,shift3]
  field_simp
  ring

lemma wage_pair (hp : ∀ σ, 0 < W σ n T) :
    wage true n g T h - wage false n g T h =
      2*n*(h - g 0*T 0 + g 0*T 1) := by
  rw [wage_eq _ _ _ _ _ (hp _),wage_eq _ _ _ _ _ (hp _)]
  simp [W,weight,det3,shift3,signed,sgn]
  ring

private lemma form_add (S : Mat3) (t : ℝ) :
    form β (g+t • adj3 S) =
      form β g + t * bracket β g S + t^2 * (det3 S + (1-β)*(S 2)^2) := by
  simp [form,adj3,bracket,det3]
  ring

def adjusted := excess β σ n g T h - err β σ n T * h^2

private lemma adjusted_eq (hp : 0 < W σ n T) : adjusted β σ n g T h =
    (W σ n T - (n:ℝ)^2)*form β g + h * bracket β g (shift3 (signed σ n) T) - h^2 := by
  rw [adjusted,err,excess,net_eq,form_add,
    show det3 (shift3 (signed σ n) T) = -W σ n T by rw [W,weight,neg_neg],
    show shift3 (signed σ n) T 2 = T 2 from rfl]
  field_simp
  ring

lemma adjusted_pair (hp : ∀ σ, 0 < W σ n T) :
    h * bracket β g T - form 1 T * form β g =
      h^2 + (adjusted β true n g T h + adjusted β false n g T h)/2 := by
  rw [adjusted_eq _ _ _ _ _ _ (hp _),adjusted_eq _ _ _ _ _ _ (hp _)]
  rw [form]
  simp [W,weight,det3,shift3,signed,sgn,bracket]
  ring

lemma tendsto_W : Tendsto (fun n => W σ n T) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 + 2*|T 0| + 2*|T 1|))] with n hn
  have h0 := abs_le.mp (le_refl |T 0|)
  have h1 := abs_le.mp (le_refl |T 1|)
  cases σ
  · simp [W,weight,det3,shift3,signed,sgn]
    have := mul_le_mul (show (n:ℝ)/2 ≤ n+T 0 by linarith)
      (show (n:ℝ)/2 ≤ n-T 1 by linarith) (by positivity) (by linarith)
    nlinarith
  · simp [W,weight,det3,shift3,signed,sgn]
    have := mul_le_mul (show (n:ℝ)/2 ≤ n-T 0 by linarith)
      (show (n:ℝ)/2 ≤ n+T 1 by linarith) (by positivity) (by linarith)
    nlinarith

structure Terms (ε : ℝ) : Prop where
  bound : 1 ≤ W σ n T
  low : 0 ≤ coef σ n T (A σ)
  high : coef σ n T (B σ) ≤ 0
  small : err β σ n T ≤ ε

private lemma coef_at (r : ℝ) :
    coef σ n T (x σ + dummy + r^2 • x (!σ)) =
      ((if σ then -T 0 else -T 1) + n -
        r^2 * ((if σ then T 1 else T 0)+n)) / W σ n T := by
  rw [coef,map_add,map_add,dummy_eq,map_smul,reads_x,reads_x,inv3,
    show det3 (shift3 (signed σ n) T) = -W σ n T by rw [W,weight,neg_neg]]
  cases σ <;> simp [adj3,shift3,signed,sgn] <;> ring

lemma eventually_terms {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Terms β σ n T ε := by
  have w := tendsto_W σ T
  filter_upwards [w.eventually (eventually_ge_atTop 1),
    (w.const_div_atTop ((1-β)*(T 2)^2)).eventually (gt_mem_nhds he),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2000 * (|T 0|+|T 1|)))] with n hw hh hb
  refine ⟨hw,?_,?_,hh.le⟩
  · rw [A,show y σ = lo^2 • x (!σ) from probe_smul .., coef_at]
    refine div_nonneg ?_ (zero_le_one.trans hw)
    unfold lo
    split <;> linarith [abs_le.mp (le_refl |T 0|),abs_le.mp (le_refl |T 1|)]
  · rw [B,show probe 0 (hi • v σ) = hi^2 • x (!σ) from probe_smul .., coef_at]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (zero_le_one.trans hw)
    unfold hi
    split <;> linarith [abs_le.mp (le_refl |T 0|),abs_le.mp (le_refl |T 1|)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Contract
