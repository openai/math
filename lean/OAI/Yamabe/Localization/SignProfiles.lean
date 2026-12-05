module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

noncomputable section
namespace Yamabe.Localization.Sign

open Set Filter Metric
open scoped Topology ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[expose] public section

structure Profiles (V : Type) where
  label : V → ℝ
  orbitCutoff : V → ℝ

def ψ (x : ℝ) : ℝ := x ^ 2 * (3 - 2 * x)

def τ (x : ℝ) : ℝ := x * (1 - x)

/-- Derivative bound at `z` for profile `b`, cutoff `x`, kinetic density `k`,
cutoff-speed-squared bound `C`, and error density `e`. -/
def SpeedBound (b : V → ℝ) (z : V) (x k C e : ℝ) : Prop :=
  ∀ (dx g : ℝ) (w : V), 0 ≤ g → dx ^ 2 ≤ C * g → ‖w‖ ^ 2 ≤ k * g →
    (6 * τ x * dx * b z + ψ x * fderiv ℝ b z w) ^ 2 ≤ g * e

/-- Continuous error densities. -/
def errL (x d k : ℝ) : ℝ := x * d ^ 2 + x * k + τ x

def errA (x r k : ℝ) : ℝ := x * r ^ 2 + x * k

/-- Here `r` and `d` denote distances to R and R ∪ P ∪ N.
`ρ > 0` fixes the outlier threshold; `L` is a bounding constant. -/
structure Estimates (p : Profiles V) (z : V) (x r d k C ρ L : ℝ) : Prop where
  label_near :
    (ψ x * p.label z)^2 ≤ 1 / 4 → (ψ x * p.label z)^2 ≤ L * errL x d k
  label_propagate :
    x * r^2 ≤ L * (errL x d k + (ψ x * p.label z)^2)
  label_speed : SpeedBound p.label z x k C (L * errL x d k)
  orbitCutoff_sq : (ψ x * p.orbitCutoff z)^2 ≤ L * errA x r k
  transition : x^8 * max 0 (r - ρ) ≤ L * (ψ x * p.orbitCutoff z)^4
  rough : x^8 * max 0 (r - ρ) ≤ L * (x * r^2)
  orbitCutoff_speed : SpeedBound p.orbitCutoff z x k C (L * errA x r k)

structure ProfileConditions (p : Profiles V) (R P N A : Set V) (B C ρ L : ℝ) : Prop where
  label_smooth : ContDiff ℝ ∞ p.label
  orbitCutoff_smooth : ContDiff ℝ ∞ p.orbitCutoff
  orbitCutoff_inv : ∀ {z w}, infDist z R = infDist w R → p.orbitCutoff z = p.orbitCutoff w
  label_inv : ∀ {z w}, infDist z P = infDist w P →
    infDist z N = infDist w N → p.label z = p.label w
  label_flip : ∀ {z w}, infDist z P = infDist w N →
    infDist z N = infDist w P → p.label z = -p.label w
  estimates : ∀ {z}, ‖z‖ ≤ B → ∀ {x}, x ∈ Icc (0:ℝ) 1 → ∀ {k}, 0 ≤ k →
    Estimates p z x (infDist z R) (infDist z A) k C ρ L

end

/-! ## Elementary estimates -/

variable {x : ℝ}

public lemma τ_nonneg (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ τ x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

public lemma τ_le (_hx : x ∈ Icc (0:ℝ) 1) : τ x ≤ x := by
  unfold τ
  linarith only [sq_nonneg x]

lemma τ_sq_le (hx : x ∈ Icc (0:ℝ) 1) : τ x ^ 2 ≤ τ x :=
  pow_le_of_le_one (τ_nonneg hx) ((τ_le hx).trans hx.2) (by decide)

lemma sq_le_ψ (hx : x ∈ Icc (0:ℝ) 1) : x^2 ≤ ψ x :=
  le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hx.2])

lemma ψ_sq_le (hx : x ∈ Icc (0:ℝ) 1) : ψ x ^ 2 ≤ 3 * x := by
  have h1 : ψ x ≤ 1 := by
    have : 0 ≤ (1 - x)^2 * (1 + 2*x) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hx.1])
    unfold ψ
    linarith only [this]
  have h0 : 0 ≤ ψ x := (sq_nonneg x).trans (sq_le_ψ hx)
  calc
    _ ≤ ψ x := pow_le_of_le_one h0 h1 (by decide)
    _ ≤ x^2 * 3 := by
      exact mul_le_mul_of_nonneg_left (by linarith only [hx.1]) (sq_nonneg _)
    _ ≤ 3 * x := by linarith only [show 0 ≤ x * (1-x) from τ_nonneg hx]

lemma x_le (hx : x ∈ Icc (0:ℝ) 1) : x ≤ 3 * τ x + ψ x ^ 2 := by
  have h : 1 + x + x^2 ≤ 3 := by
    linarith only [hx.2, pow_le_of_le_one hx.1 hx.2 (show 2 ≠ 0 from by decide)]
  calc
    x = (1 + x + x^2) * τ x + (x^2)^2 := by unfold τ; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h (τ_nonneg hx))
      (pow_le_pow_left₀ (sq_nonneg _) (sq_le_ψ hx) _)

lemma ψ_small (hx : x ∈ Icc (0:ℝ) 1) (hs : ψ x ^ 2 ≤ 1 / 4) :
    ψ x ^ 2 ≤ 12 * τ x := by
  have hp : ψ x ≤ 1 / 2 := by linarith only [hs, sq_nonneg (ψ x - 1/2)]
  have hx' : x ≤ 3 / 4 := by linarith only [hp, sq_le_ψ hx, sq_nonneg (x - 1/2)]
  calc
    _ ≤ 3 * x := ψ_sq_le hx
    _ ≤ _ := by
      unfold τ
      linarith only [mul_le_mul_of_nonneg_left hx' hx.1]

lemma ψb_sq_le {b : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hb : b^2 ≤ 1) :
    (ψ x * b)^2 ≤ 3 * x := by
  rw [mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) hb).trans (ψ_sq_le hx)

variable {q t L C M r d k : ℝ}

-- Cost densities dominate their terms.
lemma errL_d (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) : x * d^2 ≤ errL x d k :=
  (le_add_of_nonneg_right (mul_nonneg hx.1 hk)).trans
    (le_add_of_nonneg_right (τ_nonneg hx))

lemma errL_k (hx : x ∈ Icc (0:ℝ) 1) : x * k ≤ errL x d k :=
  (le_add_of_nonneg_left (mul_nonneg hx.1 (sq_nonneg d))).trans
    (le_add_of_nonneg_right (τ_nonneg hx))

lemma errL_τ (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) : τ x ≤ errL x d k :=
  le_add_of_nonneg_left
    (add_nonneg (mul_nonneg hx.1 (sq_nonneg d)) (mul_nonneg hx.1 hk))

lemma errA_r (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) : x * r^2 ≤ errA x r k :=
  le_add_of_nonneg_right (mul_nonneg hx.1 hk)

lemma errA_k (hx : x ∈ Icc (0:ℝ) 1) : x * k ≤ errA x r k :=
  le_add_of_nonneg_left (mul_nonneg hx.1 (sq_nonneg r))

public lemma errL_nonneg (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) :
    0 ≤ errL x d k := (τ_nonneg hx).trans (errL_τ hx hk)

public lemma errA_nonneg (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) :
    0 ≤ errA x r k := (mul_nonneg hx.1 hk).trans (errA_k hx)

lemma far {e : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hd : t ≤ d) (he : x * d^2 ≤ e) :
    x ≤ (t^2)⁻¹ * e := by
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos ht _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hd 2) hx).trans he

lemma speed {b : V → ℝ} {z : V} {e : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hd : ‖fderiv ℝ b z‖ ≤ M)
    (hτ : τ x ^ 2 * b z ^ 2 ≤ q * e)
    (he : x * k ≤ e)
    (hL : 2 * (36 * q * C + 3 * M^2) ≤ L) :
    SpeedBound b z x k C (L * e) := by
  intro dx g w hg hdx hw
  have hw' : (fderiv ℝ b z w)^2 ≤ M^2 * (k * g) := by
    calc
      _ = ‖fderiv ℝ b z w‖^2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (M * ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  have hx0 := hx.1
  have he0 := (mul_nonneg hx0 hk).trans he
  calc
    _ ≤ 2 * ((6 * τ x * dx * b z)^2 + (ψ x * fderiv ℝ b z w)^2) := add_sq_le
    _ = 2 * (36 * (τ x^2 * b z^2) * dx^2 + ψ x^2 * (fderiv ℝ b z w)^2) := by ring
    _ ≤ 2 * (36 * (q * e) * (C * g) + (3 * x) * (M^2 * (k * g))) := by
      have hψ := ψ_sq_le hx
      gcongr
    _ = 2 * (36 * (q * e) * (C * g) + 3 * M^2 * (x * k) * g) := by ring
    _ ≤ 2 * (36 * (q * e) * (C * g) + 3 * M^2 * e * g) := by gcongr
    _ = g * (2 * (36 * q * C + 3 * M^2) * e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL he0) hg

structure ScaleBounds (t M C L : ℝ) : Prop where
  one : 1 ≤ L
  twelve : 12 ≤ L
  three : 3 * (t^2)⁻¹ ≤ L
  regNear : 3 * M^2 ≤ L
  regFar : (t^2)⁻¹ * M^2 ≤ L
  transition : M ≤ L
  rough : M * (t^2)⁻¹ ≤ L
  speedL : 2 * (36 * 1 * C + 3 * M^2) ≤ L
  speedA : 2 * (36 * (t^2)⁻¹ * C + 3 * M^2) ≤ L

lemma exists_large (t M C : ℝ) : ∃ L, ScaleBounds t M C L := by
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop 12,
    eventually_ge_atTop (3 * (t^2)⁻¹), eventually_ge_atTop (3 * M^2),
    eventually_ge_atTop ((t^2)⁻¹ * M^2), eventually_ge_atTop M,
    eventually_ge_atTop (M * (t^2)⁻¹), eventually_ge_atTop (2 * (36 * 1 * C + 3 * M^2)),
    eventually_ge_atTop (2 * (36 * (t^2)⁻¹ * C + 3 * M^2))]
  exact fun _ => ScaleBounds.mk

lemma far_sq {b e : ℝ} (hL : ScaleBounds t M C L)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    (hb : b^2 ≤ 1) (h : t ≤ d) (he : x * d^2 ≤ e) :
    (ψ x * b)^2 ≤ L * e := by
  have he0 := (mul_nonneg hx.1 (sq_nonneg _)).trans he
  calc
    _ ≤ 3 * x := ψb_sq_le hx hb
    _ ≤ 3 * (t^2)⁻¹ * e := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (far hx.1 ht h he) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hL.three he0

lemma near {b : ℝ} (hL : ScaleBounds t M C L)
    (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (ht : 0 < t)
    (hb : b^2 ≤ 1) (h : d < t → (r = d ∧ b = 0) ∨ b^2 = 1)
    (hs : (ψ x * b)^2 ≤ 1 / 4) :
    (ψ x * b)^2 ≤ L * errL x d k := by
  have he := errL_nonneg (d := d) hx hk
  rcases le_or_gt t d with hf|hf
  · exact far_sq hL hx ht hb hf (errL_d hx hk)
  rcases h hf with ⟨_, rfl⟩|hone
  · rw [mul_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (zero_le_one.trans hL.one) he
  · rw [mul_pow, hone, mul_one] at hs ⊢
    exact (ψ_small hx hs).trans
      (mul_le_mul hL.twelve (errL_τ hx hk) (τ_nonneg hx) (zero_le_one.trans hL.one))

lemma propagate {b : ℝ} (hL : ScaleBounds t M C L)
    (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (ht : 0 < t)
    (hr : 0 ≤ r) (hrM : r ≤ M)
    (h : d < t → (r = d ∧ b = 0) ∨ b^2 = 1) :
    x * r^2 ≤ L * (errL x d k + (ψ x * b)^2) := by
  have he := errL_nonneg (d := d) hx hk
  have lift : L * errL x d k ≤ L * (errL x d k + (ψ x * b)^2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (zero_le_one.trans hL.one)
  have hr2 : r^2 ≤ M^2 := pow_le_pow_left₀ hr hrM _
  have hM := hr.trans hrM
  rcases le_or_gt t d with hf|hf
  · calc
      _ ≤ ((t^2)⁻¹ * errL x d k) * M^2 := mul_le_mul
        (far hx.1 ht hf (errL_d hx hk)) hr2 (sq_nonneg _) (by positivity)
      _ = (t^2)⁻¹ * M^2 * errL x d k := by ring
      _ ≤ L * errL x d k := mul_le_mul_of_nonneg_right hL.regFar he
      _ ≤ _ := lift
  rcases h hf with ⟨hrd, _⟩|hone
  · apply le_trans _ lift
    rw [hrd]
    exact (errL_d hx hk).trans (le_mul_of_one_le_left he hL.one)
  · rw [mul_pow, hone, mul_one]
    have h' : x ≤ 3 * (errL x d k + ψ x ^ 2) := by
      linarith only [x_le hx, errL_τ (d := d) hx hk, sq_nonneg (ψ x)]
    calc
      _ ≤ 3 * (errL x d k + ψ x ^ 2) * M^2 :=
        mul_le_mul h' hr2 (sq_nonneg _) (hx.1.trans h')
      _ = 3 * M^2 * (errL x d k + ψ x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL.regNear (add_nonneg he (sq_nonneg _))

lemma ramps {b ρ : ℝ} (hL : ScaleBounds t M C L)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) (hρ : t ≤ ρ) (hr : r ≤ M)
    (h : ρ ≤ r → b = 1) :
    x^8 * max 0 (r - ρ) ≤ L * (ψ x * b)^4 ∧
    x^8 * max 0 (r - ρ) ≤ L * (x * r^2) := by
  have hL0 := zero_le_one.trans hL.one
  have hx0 := hx.1
  rcases le_total r ρ with hf|hf
  · rw [max_eq_left (sub_nonpos.mpr hf), mul_zero]
    constructor <;> positivity
  have hr' := hρ.trans hf
  have hm := ht.le.trans (hr'.trans hr)
  have hz : max 0 (r - ρ) ≤ M := max_le hm ((sub_le_self _ (ht.le.trans hρ)).trans hr)
  rw [h hf, mul_one]
  constructor
  · have : x^8 ≤ ψ x ^ 4 := by
      rw [show 8 = 2 * 4 from rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_ψ hx) _
    rw [mul_comm]
    exact mul_le_mul (hz.trans hL.transition) this (by positivity) hL0
  · calc
      _ ≤ ((t^2)⁻¹ * (x * r^2)) * M := mul_le_mul
        ((pow_le_of_le_one hx0 hx.2 (by decide)).trans (far hx0 ht hr' le_rfl)) hz
        (le_max_left _ _) (by positivity)
      _ = M * (t^2)⁻¹ * (x * r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL.rough (by positivity)

lemma estimates {p : Profiles V} {z : V} {ρ : ℝ} (hL : ScaleBounds t M C L)
    (hx : x ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k)
    (ht : 0 < t) (hρ : t ≤ ρ) (hr : 0 ≤ r) (hrM : r ≤ M)
    (hl : p.label z ^ 2 ≤ 1) (ha : p.orbitCutoff z ^ 2 ≤ 1)
    (hdl : ‖fderiv ℝ p.label z‖ ≤ M) (hda : ‖fderiv ℝ p.orbitCutoff z‖ ≤ M)
    (hne : d < t → (r = d ∧ p.label z = 0) ∨ p.label z ^ 2 = 1)
    (hore : r < t → p.orbitCutoff z = 0)
    (hramp : ρ ≤ r → p.orbitCutoff z = 1) :
    Estimates p z x r d k C ρ L where
  label_near := near hL hx hk ht hl hne
  label_propagate := propagate hL hx hk ht hr hrM hne
  label_speed := by
    refine speed hx hk zero_le_one hdl ?_ (errL_k hx) hL.speedL
    rw [one_mul]
    exact (mul_le_of_le_one_right (sq_nonneg _) hl).trans
      ((τ_sq_le hx).trans (errL_τ hx hk))
  orbitCutoff_sq := by
    rcases le_or_gt t r with h|h
    · exact far_sq hL hx ht ha h (errA_r hx hk)
    · rw [hore h, mul_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (zero_le_one.trans hL.one) (errA_nonneg hx hk)
  transition := (ramps hL hx ht hρ hrM hramp).1
  rough := (ramps hL hx ht hρ hrM hramp).2
  orbitCutoff_speed := by
    refine speed hx hk (by positivity) hda ?_ (errA_k hx) hL.speedA
    rcases le_or_gt t r with h|h
    · exact (mul_le_of_le_one_right (sq_nonneg _) ha).trans
        (((τ_sq_le hx).trans (τ_le hx)).trans (far hx.1 ht h (errA_r hx hk)))
    · rw [hore h, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (by positivity) (errA_nonneg hx hk)

/-! ## Tubes -/

variable {R P N A : Set V}

omit [NormedSpace ℝ V] in
lemma separated (hR : IsCompact R) (hP : IsCompact P)
    (hRn : R.Nonempty) (hPn : P.Nonempty) (hd : Disjoint R P) :
    ∃ δ > (0:ℝ), ∀ z : V, δ ≤ infDist z R + infDist z P := by
  obtain ⟨x, hx, hm⟩ := hR.exists_isMinOn hRn (continuous_infDist_pt P).continuousOn
  have hxP : x ∉ P := fun h => Set.disjoint_left.mp hd hx h
  refine ⟨infDist x P, (hP.isClosed.notMem_iff_infDist_pos hPn).mp hxP, ?_⟩
  intro z
  obtain ⟨y, hy, hy'⟩ := hR.exists_infDist_eq_dist hRn z
  calc
    _ ≤ infDist y P := hm hy
    _ ≤ infDist z P + dist y z := infDist_le_infDist_add_dist
    _ = _ := by rw [dist_comm, ← hy', add_comm]

def bump (t : ℝ) (R : Set V) (z : V) : ℝ :=
  Real.smoothTransition (2 - infDist z R ^ 2 / t ^ 2)

omit [NormedSpace ℝ V] in
lemma bump_mem (z : V) : bump t R z ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [NormedSpace ℝ V] in
lemma bump_zero {z : V} (ht : 0 < t) (hz : 2 * t ≤ infDist z R) :
    bump t R z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (pow_pos ht _)]
  calc
    _ ≤ (2*t)^2 := by linarith only [sq_nonneg t]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hz _

omit [NormedSpace ℝ V] in
lemma bump_one {z : V} (ht : 0 < t) (hz : infDist z R < t) :
    bump t R z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : infDist z R ^ 2 / t ^ 2 ≤ 1 :=
    (div_le_one (pow_pos ht _)).mpr (pow_le_pow_left₀ infDist_nonneg hz.le _)
  linarith only [this]

lemma smooth_bump {s : ℝ} (ht : 0 < t) (hs : 3 * t ≤ s)
    (h : ∀ z, infDist z R < s → ContDiffAt ℝ ∞ (fun x => infDist x R ^ 2) z) :
    ContDiff ℝ ∞ (bump t R) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_or_ge (infDist z R) s with hn|hf
  · exact Real.smoothTransition.contDiffAt.comp z <|
      contDiffAt_const.sub ((h z hn).div_const _)
  · have hh : 2 * t < infDist z R := by linarith only [ht, hs, hf]
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_infDist_pt R).continuousAt.eventually (lt_mem_nhds hh)]
      with y hy using bump_zero ht hy.le

omit [NormedSpace ℝ V] in
lemma dichotomy (hA : A = R ∪ P ∪ N) (hc : IsCompact A) (hn : R.Nonempty)
    {z : V} (ht : 0 < t)
    (hRP : 3 * t ≤ infDist z R + infDist z P)
    (hRN : 3 * t ≤ infDist z R + infDist z N)
    (hPN : 3 * t ≤ infDist z P + infDist z N)
    (hz : infDist z A < t) :
    (infDist z R = infDist z A ∧ bump t P z - bump t N z = 0) ∨
    (bump t P z - bump t N z)^2 = 1 := by
  have hs : R ⊆ A := by rw [hA]; exact fun _ hx => .inl (.inl hx)
  obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist (hn.mono hs) z
  have hd : dist z y < t := he ▸ hz
  rw [hA] at hy
  rcases hy with (hy|hy)|hy
  · left
    have hi : infDist z R ≤ dist z y := infDist_le_dist_of_mem hy
    have hir := hi.trans_lt hd
    refine ⟨le_antisymm (hi.trans he.ge)
      (infDist_le_infDist_of_subset hs hn), ?_⟩
    rw [bump_zero ht (show 2 * t ≤ infDist z P by linarith only [hRP, hir]),
      bump_zero ht (show 2 * t ≤ infDist z N by linarith only [hRN, hir]), sub_self]
  · right
    have hi : infDist z P < t := (infDist_le_dist_of_mem hy).trans_lt hd
    rw [bump_one ht hi,
      bump_zero ht (show 2 * t ≤ infDist z N by linarith only [hPN, hi])]
    norm_num
  · right
    have hi : infDist z N < t := (infDist_le_dist_of_mem hy).trans_lt hd
    rw [bump_one ht hi,
      bump_zero ht (show 2 * t ≤ infDist z P by linarith only [hPN, hi])]
    norm_num

lemma diff_sq_le {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (a - b)^2 ≤ 1 := by
  have : |a - b| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hb.1).trans ha.2, (sub_le_self _ ha.1).trans hb.2⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) this 2

lemma derivative_bound [ProperSpace V] (p : Profiles V)
    (hl : ContDiff ℝ ∞ p.label) (ha : ContDiff ℝ ∞ p.orbitCutoff)
    (R : Set V) (B : ℝ) :
    ∃ M, ∀ z, ‖z‖ ≤ B → infDist z R ≤ M ∧
      ‖fderiv ℝ p.label z‖ ≤ M ∧ ‖fderiv ℝ p.orbitCutoff z‖ ≤ M := by
  have hk := isCompact_closedBall (0:V) B
  obtain ⟨M₀, h₀⟩ := hk.exists_bound_of_continuousOn (continuous_infDist_pt R).continuousOn
  obtain ⟨M₁, h₁⟩ := hk.exists_bound_of_continuousOn
    (hl.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, h₂⟩ := hk.exists_bound_of_continuousOn
    (ha.continuous_fderiv (by simp)).continuousOn
  refine ⟨max M₀ (max M₁ M₂), ?_⟩
  intro z hz
  have hz' : z ∈ closedBall 0 B := mem_closedBall_zero_iff.mpr hz
  exact ⟨le_max_of_le_left ((le_abs_self _).trans (h₀ z hz')),
    le_max_of_le_right (le_max_of_le_left (h₁ z hz')),
    le_max_of_le_right (le_max_of_le_right (h₂ z hz'))⟩

public theorem exists_profiles [ProperSpace V]
    (hA : A = R ∪ P ∪ N)
    (hR : IsCompact R) (hP : IsCompact P) (hN : IsCompact N)
    (hRn : R.Nonempty) (hPn : P.Nonempty) (hNn : N.Nonempty)
    (hRP : Disjoint R P) (hRN : Disjoint R N) (hPN : Disjoint P N)
    {s : ℝ} (hs : 0 < s)
    (hRs : ∀ z, infDist z R < s → ContDiffAt ℝ ∞ (fun x => infDist x R ^ 2) z)
    (hPs : ∀ z, infDist z P < s → ContDiffAt ℝ ∞ (fun x => infDist x P ^ 2) z)
    (hNs : ∀ z, infDist z N < s → ContDiffAt ℝ ∞ (fun x => infDist x N ^ 2) z)
    (B C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (p : Profiles V) (L : ℝ), 1 ≤ L ∧ ProfileConditions p R P N A B C ρ L := by
  obtain ⟨a, ha, ha'⟩ := separated hR hP hRn hPn hRP
  obtain ⟨b, hb, hb'⟩ := separated hR hN hRn hNn hRN
  obtain ⟨c, hc, hc'⟩ := separated hP hN hPn hNn hPN
  obtain ⟨t, ht, ts, tρ, ta, tb, tc⟩ : ∃ t > (0:ℝ),
      3*t ≤ s ∧ 3*t ≤ ρ ∧ 3*t ≤ a ∧ 3*t ≤ b ∧ 3*t ≤ c := by
    let m := min s (min ρ (min a (min b c)))
    refine ⟨m / 3, by unfold m; positivity, ?_⟩
    rw [show 3 * (m / 3) = m by ring]
    simp only [← le_min_iff]
    exact le_rfl
  let p : Profiles V :=
    ⟨fun z => bump t P z - bump t N z, fun z => 1 - bump t R z⟩
  have hls : ContDiff ℝ ∞ p.label :=
    (smooth_bump ht ts hPs).sub (smooth_bump ht ts hNs)
  have has : ContDiff ℝ ∞ p.orbitCutoff := contDiff_const.sub (smooth_bump ht ts hRs)
  obtain ⟨M, hM⟩ := derivative_bound p hls has R B
  obtain ⟨L, hL⟩ := exists_large t M C
  refine ⟨p, L, hL.one, hls, has, ?_, ?_, ?_, ?_⟩
  · intro z w h
    simp only [p, bump, h]
  · intro z w h h'
    simp only [p, bump, h, h']
  · intro z w h h'
    simp only [p, bump, h, h', neg_sub]
  intro z hz x hx k hk
  obtain ⟨hr, hdl, hda⟩ := hM z hz
  have hAc : IsCompact A := by rw [hA]; exact (hR.union hP).union hN
  refine estimates hL hx hk ht (by linarith only [ht, tρ]) infDist_nonneg hr
    ?_ ?_ hdl hda ?_ ?_ ?_
  · exact diff_sq_le (bump_mem z) (bump_mem z)
  · exact diff_sq_le (right_mem_Icc.mpr zero_le_one) (bump_mem z)
  · exact dichotomy hA hAc hRn ht (ta.trans (ha' z)) (tb.trans (hb' z)) (tc.trans (hc' z))
  · intro h
    exact sub_eq_zero.mpr (bump_one ht h).symm
  · intro h
    change 1 - bump t R z = 1
    rw [bump_zero ht (show 2 * t ≤ infDist z R by linarith only [ht, tρ, h]), sub_zero]

end Yamabe.Localization.Sign

end

end OAI
