module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite.Contacts
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.Tower.TiltFn
import OAI.NumberTheory.Langlands.Tower.AinfOps

/-!
# One Hermite sweep

Choosing degrees and assembling endpoint bounds for any drift
with one contact (source) condition and one depth scaling (target).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open ArithmeticGeometry.Langlands

open Adic Ainf WGauss Tilt

/-- Number of contact levels to use. We have B⁵ with slack on both sides. -/
def levels (B : ℕ) := B ^ 5 - 2 * B ^ 4

lemma levels_gap {B : ℕ} (hb : 16 ≤ B) : levels B + 2 * B ^ 4 = B ^ 5 :=
  Nat.sub_add_cancel (Nat.mul_le_mul_right _ (show 2 ≤ B by omega) |>.trans
    (pow_succ' B 4).symm.le)

private lemma dense {p : ℕ} [Fact p.Prime] (k : ℕ) {x y : ℝ} (hx : 0 < x) (hlt : x < y) :
    ∃ m l : ℕ, 0 < l ∧ p ^ k ∣ l ∧ x ≤ l / (p : ℝ) ^ m ∧ l / (p : ℝ) ^ m ≤ y := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (y - x)) hp
  have pm : 0 < (p : ℝ) ^ m := by positivity
  let l := ⌈x * p ^ m⌉₊
  refine ⟨k + m, p ^ k * l, mul_pos (pow_pos (Fact.out : p.Prime).pos _)
    (Nat.ceil_pos.mpr (mul_pos hx pm)), dvd_mul_right _ _, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ pm, div_le_iff₀ pm]
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_pos hx pm).le).le.trans ?_⟩
  rw [div_lt_iff₀' (sub_pos.mpr hlt)] at hm
  linarith

/-- Choose `l / p ^ m` in the prescribed range, expressing via real `c`. -/
private lemma degree {p : ℕ} [Fact p.Prime] {B d V : ℝ} (hb : 16 ≤ B)
    (hd : 1 ≤ d) (hv : 0 < V) (hv' : V ≤ B) (k : ℕ) :
    ∃ (m l : ℕ) (c : ℝ), 0 < l ∧ p ^ k ∣ l ∧ l ≤ p ^ m ∧
      1 + 10 / B ≤ c ∧ c ≤ 1 + 11 / B ∧
      d * (l / (p : ℝ) ^ m) = c * (V / B ^ 5) := by
  have bp : 0 < B := by linarith
  have dp : 0 < d := by linarith
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let α := (V / B ^ 5) / d
  have ap : 0 < α := by unfold α; positivity
  obtain ⟨m, l, lp, dvd, lo, up⟩ := dense (p := p) k
    (x := (1 + 10 / B) * α) (y := (1 + 11 / B) * α) (by positivity) (by gcongr; norm_num)
  refine ⟨m, l, (l / (p : ℝ) ^ m) / α, lp, dvd, ?_, (le_div_iff₀ ap).mpr lo,
    (div_le_iff₀ ap).mpr up, by unfold α; field_simp⟩
  have : (l : ℝ) / p ^ m ≤ 1 := by
    apply up.trans
    unfold α
    rw [← mul_div_assoc, div_le_iff₀ dp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ B * B := by
        gcongr
        have : 11 / B ≤ 1 := (div_le_one bp).mpr (by linarith)
        linarith
      _ ≤ _ :=
        (show B * B ≤ B ^ 5 by rw [← sq]; gcongr <;> linarith).trans
          (le_mul_of_one_le_left (by positivity) (by simpa))
  exact_mod_cast (div_le_one (by positivity)).mp this

private lemma slack {B c k h : ℝ} (hb : 16 ≤ B) (hh : h ≤ B)
    (hk : k + 2 * B ^ 4 = B ^ 5) (lo : 1 + 10 / B ≤ c) (hi : c ≤ 1 + 11 / B) :
    h ≤ k ∧ c * (h + 3) ≤ B ^ 3 ∧ (B ^ 2 + h) * B ^ 3 ≤ c * (k - h) := by
  have bp : 0 < B := by linarith
  have bk : (B - 3) * B ^ 4 ≤ k - h := by
    have : B ≤ B ^ 4 := le_self_pow₀ (by linarith) (by decide)
    linarith
  have cp : 0 ≤ c := le_trans (by positivity) lo
  refine ⟨sub_nonneg.mp (le_trans (mul_nonneg (by linarith) (by positivity)) bk), ?_, ?_⟩
  · calc
      _ ≤ c * (2 * B) := by gcongr; linarith
      _ ≤ 2 * (2 * B) := by
        gcongr
        have : 11 / B ≤ 1 := (div_le_one bp).mpr (by linarith)
        linarith
      _ ≤ _ := by rw [← mul_assoc, pow_succ]; gcongr; nlinarith
  · apply le_trans _ (mul_le_mul_of_nonneg_left bk cp)
    rw [← mul_assoc, pow_succ' B 3, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : B + 10 ≤ c * B := by
      rw [← div_le_iff₀ bp, add_div, div_self bp.ne']
      exact lo
    rw [mul_right_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ B - 3))
    linarith

structure Sized (p B h d n : ℕ) (V : ℝ) : Prop where
  big : 16 ≤ B
  pos : 0 < h
  hh : h ≤ B
  early : latency d n < h
  vp : 0 < V
  vb : V ≤ B
  cap : (B : ℝ) ^ 2 / V ≤ p ^ n

variable {p : ℕ} [Fact p.Prime]
variable {B h d n : ℕ} {V : ℝ}

private theorem params [NeZero d] (sz : Sized p B h d n V) :
    ∃ (l m : ℕ) (c : ℝ) (_F : Pattern p d l m),
      0 < l ∧ 1 ≤ c ∧ c ≤ 1 + 11 / B ∧
      (d : ℝ) * (l / (p : ℝ) ^ m) = c * (V / (B : ℝ) ^ 5) ∧
      Ready p d l h (levels B) m n V ((B : ℝ) ^ 2 / V) := by
  obtain ⟨hb, hp, hh, early, hv, vb, cap⟩ := sz
  have big : (16 : ℝ) ≤ B := by exact_mod_cast hb
  have bp : (0 : ℝ) < B := by linarith
  obtain ⟨m, l, c, lp, dvd, lm, lo, hi, eq⟩ := degree (p := p) big
    (show (1 : ℝ) ≤ d by exact_mod_cast NeZero.pos d) hv vb (levels B)
  obtain ⟨hk, outside, inside⟩ := slack (k := levels B) big (Nat.cast_le.mpr hh)
    (by exact_mod_cast levels_gap hb) lo hi
  have cube : (0 : ℝ) < (B : ℝ) ^ 3 := by positivity
  have factor (x : ℝ) :
      ((B : ℝ) ^ 2 / V) / p ^ m * (((d * l : ℕ) : ℝ) * x) = (c * x) / (B : ℝ) ^ 3 := by
    rw [Nat.cast_mul]
    calc
      _ = ((B : ℝ) ^ 2 / V) * ((d : ℝ) * (l / (p : ℝ) ^ m)) * x := by ring
      _ = _ := by rw [eq]; field_simp
  obtain ⟨F⟩ := (geo p lm).exists_form d
  refine ⟨l, m, c, F, lp, le_trans (le_add_of_nonneg_right (by positivity)) lo, hi, eq,
    hp, Nat.cast_le.mp hk, dvd_mul_of_dvd_right dvd _, by positivity, cap, early, ?_, ?_⟩
  · rw [factor]
    exact (div_le_one cube).mpr outside
  · rw [factor, div_mul_cancel₀ _ hv.ne']
    exact (le_div_iff₀ cube).mpr inside

variable {D : Drift p}

/-- Auxiliary finite sweep, including both verifying bases. -/
structure Sweep (t : D.Trial) (d : ℕ) where
  ray : D.T.X → Mat d (AinfC p)
  basis : t.U → Mat d (AinfC p)
  target : Mat d (AinfC p)
  shift : Ball p
  analytic (i j) : D.T.AinfFn (fun x => ray x i j)

lemma sweep_nonempty (t : D.Trial) (d) : Nonempty (Sweep t d) :=
  ⟨⟨fun _ => 0, fun _ => 0, 0, 0, fun _ _ => .const 0⟩⟩

structure Sweep.Valid [NeZero d] {t : D.Trial} (s : Sweep t d)
    (B h n : ℕ) (V W : ℝ) (u : t.U → ℕ) : Prop where
  src (x) : Low ((B : ℝ) ^ 2 / V) (s.basis x).det (latency d n)
  nil (x : t.U) (i j) :
    ∃ z : Ball p, Deep p z V ∧ ∃ b c,
      s.ray x i j - (u x : AinfC p) ^ i.val * s.basis x 0 j = teich p z * b + p ^ h * c
  tgt : Low ((p : ℝ) ^ n) s.target.det (latency d n)
  depth : ∃ c : ℝ, 1 ≤ c ∧ c ≤ 1 + 11 / B ∧ Depth p s.shift ((1 - 1 / d) * c * W)
  focus : s.ray t.c = teich p s.shift • s.target

private lemma analytic_eval {f : D.T.X → AinfC p} (hf : D.T.AinfFn f)
    (P : Polynomial (AinfC p)) :
    D.T.AinfFn (fun x => P.eval (f x)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h g => simpa only [Polynomial.eval_add] using h.add g
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (.mul (.const _) (hf.pow _))

/-- The finite sweep. V source energy, W target energy. -/
theorem sweep [NeZero d] (t : D.Trial) (sz : Sized p B h d n V)
    {z : Ball p} {r r' W : ℝ}
    (hz : Depth p z r) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : ∀ a, D.T.TiltFn (fun x => D.y x a))
    (a : t.U → ℤ_[p])
    (hu : ∀ x : t.U, Deep p (D.y x z - z.val * epsPow p (a x))
      (p ^ (levels B + 2)))
    (hc : Depth p (D.y t.c z) r') (hlt : r' < r) (hw : W = V * r' / (B : ℝ) ^ 5) :
    ∃ s : Sweep t d, s.Valid B h n V W (fun x => rep (a x) h) := by
  obtain ⟨l, m, c, F, lp, lo, hi, eq, hready⟩ := params sz
  let x := root p m z
  let y : D.T.X → Ball p := fun w => ⟨D.y w x, D.int w _ x.property⟩
  have hx : x ^ (p ^ m) = z := root_pow ..
  have hy w : (y w).val ^ (p ^ m) = D.y w z := by
    change D.y w x ^ _ = _
    rw [← map_pow]
    exact congrArg (D.y w) (congrArg Subtype.val hx)
  have hx' : Depth p (x ^ (p ^ m)) r := hx.symm ▸ hz
  choose T src nil using fun w : t.U =>
    emission F hready lp (y := y w) (a := a w) hr hr1 hx'
      (by rw [hy, show x.val ^ _ = z.val from congrArg Subtype.val hx]; exact hu w)
  have pp := (Fact.out : p.Prime).pos
  have pm := pow_pos pp m
  have hcy : Depth p (y t.c ^ (p ^ m)) r' := by
    change Depth p ((y t.c).val ^ _) _
    rw [hy]
    exact hc
  obtain ⟨g, T', hg, tgt, hf⟩ := focus F (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr pp) n) le_rfl
    (depth_root pm hx') (depth_root pm hcy) (by gcongr)
  have dg : Depth p g ((1 - 1 / d) * c * W) := by
    have dpos := NeZero.pos d
    rw [Nat.cast_sub dpos, Nat.cast_pow, Nat.cast_one] at hg
    convert! hg using 1
    calc
      _ = (1 - 1 / (d : ℝ)) * (c * (V / (B : ℝ) ^ 5)) * r' := by rw [hw]; ring
      _ = _ := by
        rw [← eq, ← mul_assoc (1 - 1 / (d : ℝ)), sub_mul, div_mul_cancel₀ _ (by positivity)]
        ring
  refine ⟨⟨fun w => F.ray (teich p x) (teich p (y w)), T, T', g, ?_⟩,
    src, nil, tgt, ⟨c, lo, hi, dg⟩, hf⟩
  intro i j
  simp only [← F.ray_eval]
  exact analytic_eval (.teichmuller (a := y) (ha _)) _

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite
