module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SSections
public import OAI.NumberTheory.Transcendence.Exponential.RR.SLensPaths
public import OAI.NumberTheory.Transcendence.Exponential.RR.STilt
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Low-rank propagation through the log charts

A matrix-valued multivalued function `f` is given. Its transitions are by row
selection, plus errors taking values column-by-column in low dimensional
spaces specific to the transition. With high vanishing and slow growth after
removing a degree, we show jets are tiny up to low rank.

The cost in rank from the transitions is precision times log-precision.
Per chart we take logarithmically many disks in chart coordinates. On a
large subspace of inputs, jets controlling each transition error on each
disk are killed. This puts us precisely in the position to use the tilted
maximum principle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries Filter Curves Kernel
open Real (exp log)
open scoped Kronecker Topology

variable {A : Finset ℂ} {x : U A}
variable {I J : Type}

/-- Matrix-valued data on continuation paths. -/
def FieldOn (x : U A) (I J : Type) :=
  ∀ {y}, πpath x y → Matrix I J ℂ

namespace FieldOn

def Regular (f : FieldOn x I J) :=
  ∀ {y} (p : πpath x y), Hol y (fun z => f (p.trans (direct y (toU A z))))

def start (f : FieldOn x I J) (z : ℂ) := f (direct x (toU A z))

def Selector (Q : Matrix I I ℂ) [DecidableEq I] :=
  ∀ i, ∃ j, ∀ k, Q i k = if k = j then 1 else 0

variable {P Y ρ : ℝ} {n : ℕ} {w : πpath x x → ℝ}

structure Good [Fintype I] [DecidableEq I] (f : FieldOn x I J)
    (P Y ρ : ℝ) (n : ℕ) (w : πpath x x → ℝ) : Prop where
  reg : f.Regular
  growth : ∀ {y} (p : πpath x y) {t d : ℝ}, Paid t p → 0 ≤ d →
    dist (y:ℂ) x ≤ exp d →
    MatSmall (100*Y + 2*√(√P)*t + n*d) (f p)
  low : ∀ j < n, tc x j f.start = 0
  links : ∀ γ, ∃ (Q D : Matrix I I ℂ) (g : FieldOn x I J),
    Selector Q ∧ D.rank ≤ ρ * w γ ∧ g.Regular ∧
    ∀ {y} (p : πpath x y), f (γ.trans p) - Q * f p = D * g p

structure Frame (w : πpath x x → ℝ) (l : Lens x)
    (s : Finset l.Chart) (g : Finset (πpath x x)) (B : ℝ) : Prop where
  cover : l.Covers s
  tracks : Lens.Tracks s g
  large : 10000000 ≤ B
  rad : exp (-B) ≤ l.r
  chart : ∀ c ∈ s, c.fee ≤ B ∧ ∀ u : ℂ, 0 ≤ u.re → Paid (B + 100*‖u‖) (c.path u)
  refl : .refl x ∈ g
  loops : ∀ γ ∈ g, Paid B γ ∧ w γ ≤ B

lemma frame (w : πpath x x → ℝ) (l : Lens x) :
    ∃ s g B, Frame w l s g B := by
  classical
  obtain ⟨s,hs⟩ := l.exists_cover
  obtain ⟨g,hg⟩ := Lens.exists_tracks s
  let g' := insert (.refl x) g
  refine ⟨s,g',?_⟩
  apply Eventually.exists (f := atTop)
  have hc (c : l.Chart) : ∀ᶠ B in atTop, c.fee ≤ B ∧
      ∀ u : ℂ, 0 ≤ u.re → Paid (B + 100*‖u‖) (c.path u) := by
    obtain ⟨a,h⟩ := c.paid
    filter_upwards [eventually_ge_atTop c.fee, eventually_ge_atTop a] with _ h1 h2
    exact ⟨h1, fun u hu => (h u hu).mono (by gcongr)⟩
  filter_upwards [eventually_ge_atTop 10000000,
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds l.pos),
    (eventually_all_finset s).mpr (fun c _ => hc c),
    (eventually_all_finset g').mpr
      (fun γ _ => (Paid.eventually γ).and (eventually_ge_atTop (w γ)))]
    with B h1 h2 h3 h4
  exact ⟨hs, fun c hc d hd u v hu hv e =>
      Finset.mem_insert_of_mem (hg c hc d hd u v hu hv e),
    h1, h2, h3, Finset.mem_insert_self .., h4⟩

variable {l : Lens x}

def draw (f : FieldOn x I J) (n a : ℕ) (c : l.Chart) (γ : πpath x x)
    (u : ℂ) : Matrix I J ℂ :=
  l.weight n a (c.map u) • f (γ.trans (c.path u))

lemma Regular.draw_hol {f : FieldOn x I J} (hf : f.Regular) (n a : ℕ)
    (c : l.Chart) (γ : πpath x x) {u : ℂ} (hu : 0 < u.re) :
    Hol u (f.draw n a c γ) := by
  intro i j
  refine ((l.analytic_weight n a _).comp (c.analytic u)).mul
    (c.analytic_path (fun p => f (γ.trans p) i j) ?_ hu)
  intro y p
  simpa only [Path.Homotopic.Quotient.trans_assoc] using hf (γ.trans p) i j

lemma Regular.start_hol {f : FieldOn x I J} (hf : f.Regular) (l : Lens x)
    (z) (hz : z ∈ Metric.closedBall (x:ℂ) (4*l.r)) : Hol z f.start := by
  have hr : z ∈ Metric.closedBall (x:ℂ) (16*l.r) :=
    Metric.closedBall_subset_closedBall (by linarith [l.pos]) hz
  let y : U A := ⟨z,l.free hr⟩
  have hs : segment ℝ (x:ℂ) y ⊆ U A := ((convex_closedBall _ _).segment_subset
    (Metric.mem_closedBall_self (by linarith [l.pos])) hr).trans l.free
  refine (hf (direct x y)).congr ?_
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans hs)] with _ h
  rw [h]; rfl

/-! ## Sampling -/

structure Wide (c : l.Chart) (u : ℂ) : Prop where
  pos : 0 < u.re
  cone : ‖u‖ ≤ 10*u.re
  cap : c.center ∉ l.poles → u.re ≤ 1000

lemma wide_window {c : l.Chart} {u} (h : c.Window u) : Wide c u :=
  ⟨by linarith [h.re],
    by linarith [Complex.norm_le_abs_re_add_abs_im u, abs_of_nonneg h.nonneg, h.re, h.im],
    fun hn => by linarith [h.cap hn]⟩

def count (Y : ℝ) := ⌊100*log Y⌋₊ + 1
def focus (j : ℕ) := exp (j / 100)

lemma focus_pos (j : ℕ) : 0 < focus j := Real.exp_pos _

def depth (B Y : ℝ) := ⌈100 * B * Y⌉₊

open Metric

lemma sample {c : l.Chart} {u} (hu : c.Window u) (hy : u.re ≤ Y) :
    ∃ j : Fin (count Y), dist u (focus j : ℂ) ≤ focus j / 4 ∧
      ∀ v ∈ closedBall (focus j : ℂ) (focus j / 2), Wide c v := by
  have hp := (wide_window hu).pos
  let j := ⌊100*log u.re⌋₊
  have hu' := hu.re
  have hlo : focus j ≤ u.re := by
    rw [focus, ← Real.le_log_iff_exp_le hp]
    have : 0 ≤ log u.re := Real.log_nonneg (by linarith)
    linarith [Nat.floor_le (show 0 ≤ 100*log u.re by positivity)]
  have hi : u.re * (99/100) ≤ focus j := by
    calc
      _ ≤ u.re * exp (-1/100) := by
        gcongr; linarith [Real.add_one_le_exp (-1/100)]
      _ ≤ _ := by
        rw [← Real.exp_log hp, ← Real.exp_add, focus, Real.exp_le_exp]
        linarith [Nat.lt_floor_add_one (100*log u.re)]
  have hj : j < count Y := Nat.lt_succ_of_le (Nat.floor_mono (by gcongr))
  refine ⟨⟨j,hj⟩, ?_, ?_⟩
  · rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [abs_of_nonneg (by exact sub_nonneg.mpr hlo)]
    linarith [hu.im]
  · change ∀ v ∈ closedBall (focus j : ℂ) (focus j / 2), _
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    have he := abs_le.mp (Complex.abs_re_le_norm (v - focus j))
    rw [Complex.sub_re, Complex.ofReal_re] at he
    have hd := norm_sub_norm_le v (focus j : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (focus_pos j).le] at hd
    exact ⟨by linarith, by linarith, fun hn => by linarith [hu.cap hn]⟩

variable {B : ℝ}

lemma sample_est {c : l.Chart} {u} (hu : c.Window u) (hB : 1 ≤ B) (hY : 1 ≤ Y)
    {f : ℂ → ℂ} (hf : ∀ v, Wide c v → AnalyticAt ℂ f v)
    (hn : ∀ j : Fin (count Y), ∀ k < depth B Y,
      coeff k (taylorSeries (focus j : ℂ) f) = 0)
    (hb : ∀ v, Wide c v → ‖f v‖ ≤ exp (20*B*Y - 50*B*v.re)) :
    ‖f u‖ ≤ exp (-4*B*Y) := by
  have hbp : 0 < B := by linarith
  rcases le_total Y u.re with hd|hd
  · exact (hb _ (wide_window hu)).trans (Real.exp_le_exp.mpr (by nlinarith))
  obtain ⟨j, hj, hj'⟩ := sample hu hd
  have hp := focus_pos j
  have h := hol_schwarz (half_pos hp) (fun v hv => hf v (hj' v hv)) (hn j)
    (M := exp (20*B*Y)) (fun v hv => by
      have hw := hj' v (sphere_subset_closedBall hv)
      exact (hb v hw).trans (Real.exp_le_exp.mpr (by nlinarith [hw.pos])))
    (w := u) (by linarith)
  apply h.trans
  apply le_trans (b := exp (-1/2)^depth B Y * exp (20*B*Y))
  · gcongr
    apply le_trans _ ((show (1:ℝ)/2 = -1/2+1 by ring).le.trans (Real.add_one_le_exp _))
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  unfold depth
  nlinarith [Nat.le_ceil (100*B*Y)]

/-! ## Chart estimates -/

variable [Fintype I] [DecidableEq I]
  {s : Finset l.Chart} {g : Finset (πpath x x)} {f : FieldOn x I J}
  (H : Frame w l s g B) (hf : f.Good P Y ρ n w)

include H hf in
lemma draw_est (hP : B ≤ P) (hY : P ≤ Y)
    {a : ℕ} (ha : 100 * B * √(√P) ≤ a)
    {c} (hc : c ∈ s) {γ} (hg : γ ∈ g) {u} (hu : Wide c u) :
    MatSmall (10*B*Y - 50*B*u.re) (f.draw n a c γ u) := by
  intro i j
  have big := H.large
  have hbp : 0 < B := by linarith
  let p := γ.trans (c.path u)
  let t := B + (B + 100*‖u‖)
  let z := c.map u
  let d := -log ‖z‖
  have hz : ‖z‖ ≤ 3/4 := c.norm hu.pos.le
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr (c.ne hu.pos.le)
  have he : ‖z‖ = exp (-d) := by simp [d, Real.exp_log hz']
  have hd : 0 ≤ d := neg_nonneg.mpr (Real.log_nonpos hz'.le (by linarith))
  have hdist : dist (c.pt u : ℂ) x ≤ exp d := by
    rw [c.val_pt hu.pos.le, l.dist_z, show c.map u = z from rfl, div_le_iff₀ hz',
      he, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact l.le_one
  have gr := hf.growth (t := t) p
    ((H.loops γ hg).1.trans ((H.chart c hc).2 u hu.pos.le)) hd hdist i j
  let S := √(√P)
  have hlo : 1 ≤ S := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hi : S ≤ Y := by
    unfold S
    rw [Real.sqrt_le_left (by linarith)]
    exact (show √P ≤ Y by rw [Real.sqrt_le_left (by linarith)]; nlinarith only [big,hP,hY]).trans
      (by nlinarith only [big,hP,hY])
  have gc : 100*Y + 2*S*t ≤ 5*B*Y + 2000*S*u.re := by
    unfold t
    nlinarith only [big,hP,hY,hlo,hi,hu.cone]
  change ‖l.weight n a z * f p i j‖ ≤ _
  rw [norm_mul, Lens.weight, norm_mul, norm_pow, norm_pow, he, ← Real.exp_nat_mul]
  rcases em (c.center ∈ l.poles) with hp|hp
  · apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (l.poly_decay c hu.pos.le hp) _) (by positivity)) gr (norm_nonneg _) (by positivity))
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hl : 2000*S + 50*B ≤ a := by nlinarith only [big,hlo,ha]
    linarith only [gc, mul_le_mul_of_nonneg_right hl hu.pos.le, show 0 ≤ B*Y from
      mul_nonneg hbp.le (by linarith)]
  · apply le_trans (mul_le_mul (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (l.poly_small hz))) gr (norm_nonneg _) (by positivity))
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [gc,big,hP,hY,hlo,hi,hu.cap hp]

def jump (f : FieldOn x I J) (n a : ℕ) (c : l.Chart) (γ : πpath x x)
    (Q : Matrix I I ℂ) (u : ℂ) :=
  f.draw n a c γ u - Q * f.draw n a c (.refl x) u

variable {a : ℕ} {Q : Matrix I I ℂ}

include hf in
lemma hol_jump (c : l.Chart) (γ : πpath x x) {u : ℂ} (hu : 0 < u.re) :
    Hol u (f.jump n a c γ Q) :=
  (Regular.draw_hol hf.reg _ _ _ _ hu).sub ((Hol.const Q).mul (Regular.draw_hol hf.reg _ _ _ _ hu))

variable [Fintype J]

include hf in
lemma jump_rank (a) (γ) :
    ∃ Q, Selector Q ∧ ∀ (c : l.Chart) (u : ℂ), 0 < u.re → ∀ k,
      LowRank (ρ * w γ) (tc u k (f.jump n a c γ Q)) := by
  obtain ⟨Q,D,v,hQ,hD,hv,he⟩ := hf.links γ
  refine ⟨Q,hQ,fun c u hu k => ?_⟩
  have eqn : f.jump n a c γ Q = fun t => D * v.draw n a c (.refl x) t := by
    funext t
    rw [jump, draw, draw, draw, Matrix.mul_smul, ← smul_sub,
      Path.Homotopic.Quotient.refl_trans, he, Matrix.mul_smul]
  rw [eqn, tc_left (hv.draw_hol _ _ _ _ hu)]
  exact (Nat.cast_le.mpr (Matrix.rank_mul_le_left ..)).trans hD

omit [Fintype J] in
lemma Selector.row (hQ : Selector Q) (M : Matrix I J ℂ) (i j) :
    ∃ k, (Q * M) i j = M k j := by
  obtain ⟨k,hk⟩ := hQ i
  exact ⟨k, by simp [Matrix.mul_apply, hk]⟩

/-! ## Using a right multiplier -/

structure Tests (f : FieldOn x I J) (n a : ℕ) (s : Finset l.Chart) (g : Finset (πpath x x))
    (B Y : ℝ) (M : Matrix J J ℂ) : Prop where
  small : MatSmall 1 M
  center : ∀ j : Fin (l.extra a), tc x (n+j.val) f.start * M = 0
  jumps : ∀ γ ∈ g, ∃ Q, Selector Q ∧ ∀ c ∈ s, ∀ (j : Fin (count Y)) (k : Fin (depth B Y)),
    tc (focus j) k (f.jump n a c γ Q) * M = 0

include H hf in
lemma draw_merge (hP : B ≤ P) (hY : P ≤ Y)
    (ha : 100 * B * √(√P) ≤ a)
    (hJ : Charge J (2*Y))
    {M} (hM : Tests f n a s g B Y M)
    {c d} (hc : c ∈ s) (hd : d ∈ s) {u v} (hu : c.Window u) (hv : d.Window v)
    (he : c.map u = d.map v) (i j) :
    ∃ k, ‖(f.draw n a c (.refl x) u * M) i j‖ ≤
      ‖(f.draw n a d (.refl x) v * M) k j‖ + exp (-4*B*Y) := by
  let γ := c.crossing d he
  have hγ : γ ∈ g := H.tracks c hc d hd u v hu hv he
  obtain ⟨Q, hQ, ht⟩ := hM.jumps γ hγ
  have jump : ‖(f.jump n a d γ Q v * M) i j‖ ≤ exp (-4*B*Y) := by
    have hB := H.large
    refine sample_est hv (by linarith) (by linarith)
      (fun _ hw => ((hol_jump hf d γ hw.pos).mul (Hol.const M)) i j) ?_ ?_
    · intro r k hk
      have hp : 0 < (focus r : ℂ).re := by simpa using focus_pos r
      rw [← tc_apply, tc_right (hol_jump hf d γ hp), ht d hd r ⟨k,hk⟩]
      rfl
    · intro z hw
      have ha' := draw_est H hf hP hY ha hd hγ hw
      have hb := draw_est H hf hP hY ha hd H.refl hw
      apply MatSmall.mono (hJ.mul (ha'.sub (b := 10*B*Y - 50*B*z.re) ?_) hM.small)
        _ i j
      · intro i' j'
        obtain ⟨k,hk⟩ := hQ.row (f.draw n a d (.refl x) z) i' j'
        rw [hk]
        exact hb k j'
      · rw [max_self]; nlinarith only [hB,hP,hY]
  have heq : f.draw n a d γ v = f.draw n a c (.refl x) u := by
    rw [draw, draw, he, Path.Homotopic.Quotient.refl_trans]
    unfold γ Lens.Chart.crossing
    rw [turn_eval f]
  obtain ⟨k,hk⟩ := hQ.row (f.draw n a d (.refl x) v * M) i j
  rw [FieldOn.jump, Matrix.sub_mul, heq, Matrix.mul_assoc, Matrix.sub_apply, hk] at jump
  exact ⟨k, sub_le_iff_le_add'.mp ((norm_sub_norm_le ..).trans jump)⟩

include H hf in
lemma tested (hP : B ≤ P) (hY : P ≤ Y)
    (ha : 100 * B * √(√P) ≤ a) (hsize : (l.poles.card*a : ℕ) ≤ Y)
    (hJ : Charge J (2*Y)) (hn : n ≤ Y)
    {M} (hM : Tests f n a s g B Y M) {k : ℕ} (hk : k ≤ 2*Y) :
    MatSmall (-Y) (tc x k f.start * M) := by
  have hB := H.large
  have hc := Regular.start_hol hf.reg l
  have hz := hc x (mem_closedBall_self (by linarith [l.pos]))
  have hd c (hs : c ∈ s) (u) (hu : c.Window u) :=
    hJ.mul (draw_est H hf hP hY ha hs H.refl (wide_window hu)) hM.small
  have hpatch : l.Patch s Y (exp (-4*B*Y)) n a
      (fun z (p : I × J) => (f.start z * M) p.1 p.2)
      (fun c u p => (f.draw n a c (.refl x) u * M) p.1 p.2) := by
    refine {
      cover := H.cover
      large := by linarith
      pos := by positivity
      price := fun c hs => (H.chart c hs).1.trans (hP.trans hY)
      center := fun p z hw => ((hc z hw).mul (.const M)) p.1 p.2
      low := ?_
      hol := fun c _ u hu p =>
        ((Regular.draw_hol hf.reg _ _ c _ (wide_window hu).pos).mul (.const M)) p.1 p.2
      bounded := ?_
      deep := ?_
      merge := ?_
      outer := ?_
    }
    · intro p j hj
      rw [← tc_apply, tc_right hz]
      by_cases h : j < n
      · rw [hf.low j h, Matrix.zero_mul]; rfl
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [hM.center ⟨j, by omega⟩]; rfl
    · refine ⟨exp (10*B*Y + 1 + 2*Y), fun c hs u hu p =>
        ((hd c hs u hu).mono ?_) p.1 p.2⟩
      nlinarith only [hB, hu.nonneg]
    · intro c hs u hu h p
      exact ((hd c hs u hu).mono (by nlinarith only [hB,hP,hY,h])) p.1 p.2
    · intro c hs d hs' u v hu hv he p
      obtain ⟨i,hi⟩ := draw_merge H hf hP hY ha hJ hM hs hs' hu hv he p.1 p.2
      exact ⟨(i,p.2),hi⟩
    · intro c _ u hu hw p
      rw [draw, Path.Homotopic.Quotient.refl_trans, c.outer hu.nonneg hw,
        Matrix.smul_mul, Matrix.smul_apply]; rfl
  intro i j
  rw [← tc_right hz]
  exact hpatch.estimate (d := B) (by linarith) H.rad
    (Real.exp_le_exp.mpr (by nlinarith only [hB,hP,hY])) hn hsize (i,j) k hk

/-! ## Cost of testing -/

variable [DecidableEq J]

omit [DecidableEq I] in
private lemma annihilate {K : Type} [Fintype K] {A : K → Matrix I J ℂ} {r : K → ℝ}
    (h : ∀ k, LowRank (r k) (A k)) :
    ∃ M : Matrix J J ℂ, MatSmall 1 M ∧ LowRank (∑ k, r k) (1-M) ∧ ∀ k, A k * M = 0 := by
  classical
  let S := blockDiagonal A * Matrix.of (fun p j => if p.1 = j then (1 : ℂ) else 0)
  have he (i k j) : S (i,k) j = A k i j := by
    simp [S, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  have hr : LowRank (∑ k, r k) S := (LowRank.blockDiagonal h).mul_right _
  obtain ⟨g,Y,hg,hY,-⟩ := exists_interpolation (A := S) (Fintype.card_fin S.rank)
  let U := basisMap ℂ g * Y
  have hu : MatSmall 0 U := hY.extend_rows g.injective
  refine ⟨1-U, by simpa using MatSmall.one.sub hu, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact (Nat.cast_le.mpr ((rank_mul_le_right ..).trans
      ((rank_le_card_height Y).trans (Fintype.card_fin _).le))).trans hr
  · have hs : S * (1-U) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      unfold U
      rw [← Matrix.mul_assoc, mul_basisMap, hg, sub_self]
    intro k
    ext i j
    simpa only [Matrix.mul_apply, he, Matrix.zero_apply] using congrArg (fun T => T (i,k) j) hs

include H hf in
lemma tested_exists (a : ℕ) (hρ : 0 ≤ ρ) :
    ∃ M, Tests f n a s g B Y M ∧
      LowRank (l.extra a * (Fintype.card I : ℝ) +
        ((g.card : ℝ) * (s.card * (count Y * depth B Y : ℝ))) * (ρ*B))
        (1-M) := by
  choose Q hQ ht using (jump_rank (l := l) hf a)
  let jumps : Type := g × s × Fin (count Y) × Fin (depth B Y)
  let A : Fin (l.extra a) ⊕ jumps → Matrix I J ℂ :=
    Sum.elim (fun j => tc x (n+j.val) f.start)
      (fun (γ,c,j,k) => tc (focus j) k (f.jump n a c.val γ (Q γ)))
  let r : Fin (l.extra a) ⊕ jumps → ℝ := Sum.elim (fun _ => Fintype.card I) (fun _ => ρ*B)
  have hl (i) : LowRank (r i) (A i) := by
    rcases i with j|⟨γ,c,j,k⟩
    · exact Nat.cast_le.mpr (rank_le_card_height _)
    · have hp : 0 < (focus j : ℂ).re := by simpa using focus_pos j
      exact (ht γ c _ hp k).mono (mul_le_mul_of_nonneg_left (H.loops γ γ.prop).2 hρ)
  obtain ⟨M,hm,hr,ha⟩ := annihilate hl
  refine ⟨M, ⟨hm, fun j => ha (.inl j), fun γ hg =>
    ⟨Q γ, hQ γ, fun c hc j k => ha (.inr (⟨γ,hg⟩,⟨c,hc⟩,j,k))⟩⟩, ?_⟩
  simpa [Fintype.sum_sum_type, r, jumps] using hr

private lemma eventually_order (l : Lens x) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ P : ℝ in atTop, ∃ a, 100*B*√(√P) ≤ (a : ℕ) ∧
      l.extra a ≤ η * √P ∧ (l.poles.card*a : ℕ) ≤ P := by
  let e := 4 * ((l.poles.card:ℝ) * (100*B+1) + 1)
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).eventually
      (eventually_ge_atTop (e/η))] with P hP h
  let S := √(√P)
  have hs : 1 ≤ S := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hP)
  have hz : 0 ≤ S := by linarith
  let a := ⌈100*B*S⌉₊
  have ha : a ≤ (100*B+1)*S :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hex : l.extra a ≤ η * √P := by
    calc
      _ ≤ e * S := by
        unfold e Lens.extra
        push_cast
        linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg l.poles.card)]
      _ ≤ (S*η)*S := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp h) hz
      _ = _ := by nlinarith [congrArg (η * ·) (Real.sq_sqrt (Real.sqrt_nonneg P))]
  refine ⟨a, Nat.le_ceil _, hex, ?_⟩
  apply le_trans _ (hex.trans _)
  · exact Nat.cast_le.mpr (by unfold Lens.extra; omega)
  · nlinarith [Real.sq_sqrt (show 0 ≤ P by linarith), Real.sqrt_nonneg P]

/-- Uniform sensitivity estimate under analytic transition defects. -/
theorem propagate (w : πpath x x → ℝ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ P : ℝ in atTop,
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        {Y ρ : ℝ} {n : ℕ} (f : FieldOn x I J),
        P ≤ Y → 0 ≤ ρ → n ≤ Y → Charge J (2*Y) →
        f.Good P Y ρ n w →
        ∃ M : Matrix J J ℂ,
          LowRank (η * √P * Fintype.card I + ρ*K*Y*(1+log Y)) (1-M) ∧
          ∀ k : ℕ, k ≤ 2*Y → MatSmall (-Y) (tc x k f.start * M) := by
  obtain ⟨l⟩ := Lens.nonempty x
  obtain ⟨s,g,B,h⟩ := frame w l
  have hb := h.large
  have hb' : 0 < B := by linarith
  let K₀ := g.card * (s.card * (100 * (101*B))) * B
  filter_upwards [eventually_ge_atTop K₀] with K hK
  filter_upwards [eventually_ge_atTop B, eventually_order l hη hη' hb'] with P hP ht
  obtain ⟨a, ha, hex, hsize⟩ := ht
  intro I J _ _ _ _ Y ρ n f hY hρ hn hJ hf
  obtain ⟨M,hM,hr⟩ := tested_exists h hf a hρ
  refine ⟨M, hr.mono ?_, fun _ => tested h hf hP hY ha (hsize.trans hY) hJ hn hM⟩
  apply add_le_add (mul_le_mul_of_nonneg_right hex (Nat.cast_nonneg _))
  have hy : 0 < Y := by linarith
  have hl := Real.log_nonneg (show 1 ≤ Y by linarith)
  have hc : count Y ≤ 100*(1+log Y) := by
    rw [count]; push_cast
    linarith [Nat.floor_le (show 0 ≤ 100*log Y by positivity)]
  have hd : depth B Y ≤ (101*B)*Y :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith only [hb,hP,hY])
  calc
    _ ≤ g.card * (s.card * ((100*(1+log Y)) * ((101*B)*Y))) * (ρ*B) := by gcongr
    _ = ρ*K₀*Y*(1+log Y) := by unfold K₀; ring
    _ ≤ _ := by gcongr

end FieldOn
end OAI.NumberTheory.Transcendence.Exponential.RR.S
