/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Heading
public import OAI.NumberTheory.RankCircuits.Freeze.Flash
public import OAI.NumberTheory.RankCircuits.SPD.HChamber

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Harp MatTrop


@[internal] def pound (c : ℕˢ) (v : Pole) : Pole := ★((c:ℤ) • v)

theorem pull_pound (m : Move) (c : ℕˢ) (v : Pole) :
    pullCols m (pound c v) = pound c (pullPole m v) := by
  rw [pullCols_eq]; standardize
  ext b; rw [Pi.smul_apply, Pi.smul_apply,Matrix.mulVec_smul]

variable {E : EC.Env} {r : Row} {c : ℕˢ} {t a η : ℝˢ}
  {v : Pole} {d : Glow}

structure Glint (E : EC.Env) (r : Row) (c : ℕˢ) (η : ℝˢ) : Prop where
  rate : η = baseDensity E (rowLevel r) (rowBit r) * (c:ℝˢ)^2
  fine : Fine E (QS 1400) η

theorem Glint.one : Glint E r 1 (baseDensity E (rowLevel r) (rowBit r)) :=
  ⟨by standardize; simp, by trop⟩
theorem Glint.level : Glint E r (levelC E (rowLevel r) (rowBit r))
    (levelPrice E (rowLevel r) (rowBit r)) :=
  ⟨rfl, by trop⟩


theorem Glint.unit (h : Glint E r c η) : (1 : ℝˢ) ≤ c := by
  have : 0 < (c:ℝˢ) := by trop [h.rate,h.fine]
  standardize with this
  have : 0 < c := by exact_mod_cast this
  exact_mod_cast this

structure Gilt (E : EC.Env) (r : Row) (c : ℕˢ) (η : ℝˢ) : Prop extends Glint E r c η where
  liter : gravel ≺ η

theorem Gilt.level : Gilt E r (levelC E (rowLevel r) (rowBit r))
    (levelPrice E (rowLevel r) (rowBit r)) :=
  ⟨Glint.level, by trop⟩

/-- Scalar normalization. -/
def fx (a : ℝˢ) (P : ℝ) : ℝˢ := hsqrt (hexp a) / std (Real.sqrt P)

theorem fx_bound (b : NS a) (P : ℝ) : fx a P ≼ 1 := by
  have exp : hexp a ≼ 1 :=
    (b.map' Real.exp Real.continuous_exp (by standardize; rfl)).bounded
  rw [fx,div_eq_mul_inv,show (std (Real.sqrt P))⁻¹ = std ((Real.sqrt P)⁻¹) by standardize; rfl]
  trop

theorem Glint.heading (h : Glint E r c η) (t a : ℝˢ) {P : ℝ} (p : 0 < P) (v : Pole) (b) :
    heading E r (t+a) (pound c v) (η * std P) b = fx a P • beam t v b := by
  rw [Harp.heading, show pound c v = (★((c:ℤ)) : ℤˢ) • v by standardize; rfl,
      shine_smul,shine_eq t]
  have e : rowPrice E r (t+a) * (colK t)^2 * (c:ℝˢ)^2 = η * hexp a := by
    rw [rowPrice_centered,h.rate]; ring
  have n : 0 < η := by trop [h.fine]
  have k := (colK_spec t).1
  have nm : 0 ≤ rowPrice E r (t+a) := by trop [colK_spec a]
  rw [Freeze.fx]
  generalize rowPrice E r (t+a) = q at *
  generalize colK t = K at *
  standardize with n k nm e
  rw [smul_smul,smul_smul]
  norm_cast
  congr 1
  field_simp
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt nm,Real.sq_sqrt (mul_nonneg n.le p.le),Real.sq_sqrt p.le,
    Real.sq_sqrt (Real.exp_pos _).le]
  linear_combination P * e

theorem Glint.points (h : Glint E r c η) (k : Tracks t v d) (n : NS a) (m : hvnorm d ≼ 1)
    {P : ℝ} (p : 0 < P) :
    Points E (QS 1400) r (t+a) (pound c v) (η * std P) (fx a P • d) := by
  have p' : 0 < std P := by standardize; assumption
  refine ⟨by trop [h.fine,h.rate,h.unit],by trop [fx_bound n P],k.most.mono fun b _ => ?_⟩
  rw [h.heading _ _ p, show Freeze.fx a P • beam t v b - Freeze.fx a P • d =
    Freeze.fx a P • (beam t v b - d) by standardize; rw [smul_sub]]
  trop [fx_bound n P]

section
variable (p : HPanel (Port E)) (g : Pilot E) (x : Port E → ℝ)

def swept (P : ℝ) : Lights E :=
  fx p.b P • view E g (stdLight E x)

theorem swept_sq (h : arrive E g = p.c) :
    hvnorm (swept p g x 1)^2 = p.price (std x) := by
  rw [show p.price (std x) = hexp p.b * sight E p.c (stdLight E x) by standardize; rfl]
  rw [← h, ← view_sq,swept,fx]
  standardize
  simp [Grid.vnorm_smul, mul_pow,Real.sq_sqrt (Real.exp_pos _).le]

theorem view_bound (f : Fair E g) :
    hvnorm (view E g (stdLight E x)) ≼ 1 := by
  unfold view
  trop only [f.frob,stdLight_bound E x]

theorem swept_bound (f : Fair E g) (b : NS p) (P) : hvnorm (swept p g x P) ≼ 1 := by
  unfold swept
  trop only [fx_bound b.pan_b P,view_bound g x f]

end

theorem Glint.sails (h : Glint E r c η)
    {p : HPanel (Port E)} {g : Pilot E} {k : ℕˢ} {x : Port E → ℝ}
    (f : Fair E g) (tr : Tracks t v (flash E k (stdLight E x))) (b : NS p)
    {P : ℝ} (hp : 0 < P) :
    Points E (QS 1400) r (t+p.b) (pullCols (sail E k g) (pound c v)) (η * std P)
      (flash E k (swept p g x P)) := by
  rw [pull_pound,swept,flash_smul]
  exact h.points (tr.sail E k f) b.pan_b (by rw [flash_norm]; exact view_bound g x f) hp

open Matrix SPD

theorem swept_wick (p : Panel (Port E)) {x : Port E → ℝ} (hx : x ≠ 0) :
    ∃ g, arrive E g = std p.c ∧
      swept (std p) g x (p.price x) = hsingle (std (stern E)) 1 := by
  unfold swept fx
  have pv := p.c.eval_pos hx
  standardize
  obtain ⟨g,h,d⟩ := pull_of_eval (show p.c.eval x =
      (1 : SPD (Port E)).eval (Pi.single (stern E) √(p.c.eval x)) by simp [← sq,pv.le])
  refine ⟨star g,by rwa [star_star],?_⟩
  rw [val_star,transpose_transpose,d]
  ext i
  by_cases e : i = stern E <;> simp [e]
  rw [Panel.price,Real.sqrt_mul (Real.exp_pos _).le]
  field_simp

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
