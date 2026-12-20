module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import OAI.NumberTheory.RankCircuits.XL.Seed.Ascent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-!
Completed functional equations, using pairs of entire functions.
Closed under virtual products.
-/

open DirSeries Filter
open scoped Topology ComplexConjugate


def scale (N : ℚ) := wave (Real.log N / 2)

lemma scale_ne (N : ℚ) (s : ℂ) : scale N s ≠ 0 := wave_ne _ _
lemma diff_scale (N : ℚ) : Differentiable ℂ (scale N) := diff_wave _
lemma anchor_scale (N : ℚ) : Anchor (scale N) := anchor_wave _
lemma scale_conj (N : ℚ) (s : ℂ) : scale N (conj s) = conj (scale N s) := wave_conj _ _

@[simp] lemma scale_one (s : ℂ) : scale 1 s = 1 := by simp [scale,wave]

lemma scale_mul {N M : ℚ} (n : 0 < N) (m : 0 < M) (s : ℂ) :
    scale (N*M) s = scale N s * scale M s := by
  unfold scale
  rw [Rat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div, wave_add]

def completed (E : Echo) (d : ℤ) (N : ℚ) (s : ℂ) :=
  scale N s * diskGamma s ^ d * E.L s

lemma completed_ne (E : Echo) (d : ℤ) (N : ℚ) {s : ℂ} (hs : 0 < s.re) :
    completed E d N s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (scale_ne _ _) (zpow_ne_zero _ (diskGamma_ne hs))) (E.L_ne _)

lemma diff_completed (E : Echo) (d : ℤ) (N : ℚ) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (completed E d N) s :=
  let h := lt_trans zero_lt_one hs
  ((diff_scale _ _).mul ((diff_diskGamma h).zpow (Or.inl (diskGamma_ne h)))).mul
    (E.hasDerivAt hs).differentiableAt

lemma anchor_completed (E : Echo) (d : ℕ) (N : ℚ) :
    Anchor (completed E d N) := by
  unfold completed; simp only [zpow_natCast]
  exact ((anchor_scale _).mul (diskGamma_anchor.pow d)).mul (echo_anchor E)

/-- Conjugated reflection. -/
def flip (A : ℂ → ℂ) (s : ℂ) := conj (A (1-conj s))

lemma diff_bar {A : ℂ → ℂ} (h : Differentiable ℂ A) :
    Differentiable ℂ (fun s ↦ conj (A (conj s))) :=
  fun s ↦ by
    have := (h (conj s)).conj_conj
    rw [RCLike.conj_conj] at this
    exact this

lemma diff_flip {A : ℂ → ℂ} (h : Differentiable ℂ A) :
    Differentiable ℂ (flip A) := diff_bar (h.comp (differentiable_const _ |>.sub differentiable_id))

structure Reflect (E : Echo) (d : ℤ) (N : ℚ) (μ : ℂ) (A B : ℂ → ℂ) : Prop where
  pos : 0 < N
  da : Differentiable ℂ A
  db : Differentiable ℂ B
  upperA : Rises A
  upperB : Rises B
  anchorA : Anchor A
  anchorB : Anchor B
  eq : ∀ s : ℂ, 1 < s.re → A s = completed E d N s * B s
  ne : ∀ s : ℂ, 1 < s.re → B s ≠ 0
  fe : ∀ s, A s * flip B s = μ * flip A s * B s

def Mirror (E : Echo) (d : ℤ) (N : ℚ) (μ : ℂ) :=
  ∃ A B, Reflect E d N μ A B

variable {E F : Echo} {d e : ℤ} {N M : ℚ} {μ ν : ℂ} {A B : ℂ → ℂ}

lemma entire_unique (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    {z : ℂ} (h : ∃ᶠ s in 𝓝[≠] z, A s = B s) (s : ℂ) : A s = B s :=
  congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun s _ ↦ ha.analyticAt s)
    (fun s _ ↦ hb.analyticAt s) h) s

lemma entire_right (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ s : ℂ, 1 < s.re → A s = B s) (s : ℂ) : A s = B s := by
  refine entire_unique ha hb (z := 2) (Eventually.frequently ?_) _
  exact (Complex.continuous_re.continuousAt.continuousWithinAt.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))).mono h

lemma entire_ne (ha : Differentiable ℂ A) {s : ℂ} (h : A s ≠ 0) (z : ℂ) :
    ∀ᶠ x in 𝓝[≠] z, A x ≠ 0 :=
  not_frequently.mp fun f ↦ h (entire_unique ha (differentiable_const _) f s)

lemma Reflect.also_ne (h : Reflect E d N μ A B) (s : ℂ) (hs : 1 < s.re) : A s ≠ 0 := by
  rw [h.eq s hs]
  exact mul_ne_zero (completed_ne _ _ _ (lt_trans zero_lt_one hs)) (h.ne s hs)

lemma Reflect.flip_ne (h : Reflect E d N μ A B) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, flip B s ≠ 0 :=
  entire_ne (diff_flip h.db) (s := -1)
    ((map_ne_zero _).mpr (h.ne (1-conj (-1)) (by norm_num))) z

lemma Reflect.norm (h : Reflect E d N μ A B) : ‖μ‖ = 1 := by
  obtain ⟨s,hb,ha⟩ := ((h.flip_ne 0).and
    (entire_ne h.da (h.also_ne 2 (by norm_num)) 0)).exists
  have e1 := congrArg (‖·‖) (h.fe s)
  have e2 := congrArg (‖·‖) (h.fe (1-conj s))
  simp [flip] at e1 e2
  have : ‖μ‖^2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))
    rw [flip, RCLike.norm_conj,one_mul]
    linear_combination -‖μ‖*e2 - e1
  nlinarith [norm_nonneg μ]

@[simp] lemma completed_zero (s : ℂ) : completed 0 0 1 s = 1 := by simp [completed]

lemma completed_add (E F : Echo) (d e : ℤ) (n : 0 < N) (m : 0 < M) {s : ℂ}
    (h : 1 < s.re) : completed (E+F) (d+e) (N*M) s =
      completed E d N s * completed F e M s := by
  unfold completed
  rw [scale_mul n m,zpow_add₀ (diskGamma_ne (lt_trans zero_lt_one h)),Echo.L_add _ _ h]
  ring

namespace Mirror

lemma zero : Mirror 0 0 1 1 :=
  ⟨fun _ ↦ 1,fun _ ↦ 1,one_pos,differentiable_const _,differentiable_const _,
    Rises.const _, Rises.const _,Anchor.one,Anchor.one,by simp,by simp,by simp [flip]⟩

lemma pos (h : Mirror E d N μ) : 0 < N := let ⟨_,_,r⟩ := h; r.pos
lemma norm (h : Mirror E d N μ) : ‖μ‖ = 1 := let ⟨_,_,r⟩ := h; r.norm
lemma ne (h : Mirror E d N μ) : μ ≠ 0 := norm_pos_iff.mp (by rw [h.norm]; exact one_pos)

lemma add (h : Mirror E d N μ) (g : Mirror F e M ν) :
    Mirror (E+F) (d+e) (N*M) (μ*ν) := by
  obtain ⟨A,B,r⟩ := h
  obtain ⟨C,D,t⟩ := g
  refine ⟨fun s ↦ A s*C s,fun s ↦ B s*D s,mul_pos r.pos t.pos,r.da.mul t.da,r.db.mul t.db,
    r.upperA.mul t.upperA, r.upperB.mul t.upperB,
    r.anchorA.mul t.anchorA,r.anchorB.mul t.anchorB,fun s hs ↦ ?_,
    fun s hs ↦ mul_ne_zero (r.ne s hs) (t.ne s hs),fun s ↦ ?_⟩
  · rw [completed_add _ _ _ _ r.pos t.pos hs,r.eq s hs,t.eq s hs]; ring
  · simp only [flip,map_mul]
    change A s * C s * (flip B s * flip D s) = _
    rw [mul_mul_mul_comm, r.fe, t.fe]; unfold flip; ring

lemma neg (h : Mirror E d N μ) : Mirror (-E) (-d) N⁻¹ μ⁻¹ := by
  have ne := h.ne
  obtain ⟨A,B,r⟩ := h
  have p := inv_pos.mpr r.pos
  refine ⟨B,A,p,r.db,r.da,r.upperB,r.upperA,r.anchorB,r.anchorA,fun s hs ↦ ?_,
    r.also_ne,fun s ↦ ?_⟩
  · rw [r.eq s hs, ← mul_assoc, ← completed_add _ _ _ _ p r.pos hs,
      neg_add_cancel, neg_add_cancel, inv_mul_cancel₀ r.pos.ne',completed_zero,one_mul]
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ ne]
    linear_combination -r.fe s

lemma sub (h : Mirror E d N μ) (g : Mirror F e M ν) :
    Mirror (E-F) (d-e) (N/M) (μ/ν) := by
  simp only [sub_eq_add_neg,div_eq_mul_inv]
  exact h.add g.neg

lemma bar (h : Mirror E d N μ) :
    Mirror E.bar d N (conj μ) := by
  obtain ⟨A,B,r⟩ := h
  refine ⟨fun s ↦ conj (A (conj s)), fun s ↦ conj (B (conj s)),
    r.pos,diff_bar r.da,diff_bar r.db,r.upperA.bar,r.upperB.bar,r.anchorA.bar,r.anchorB.bar,
    fun s hs ↦ ?_,fun s hs ↦ (map_ne_zero _).mpr (r.ne (conj s) hs),fun s ↦ ?_⟩
  · rw [r.eq (conj s) hs]
    simp [completed,scale_conj,diskGamma_conj,Echo.L_bar]
  · simpa [flip] using congrArg (conj) (r.fe (conj s))

lemma nsmul (h : Mirror E d N μ) (n : ℕ) :
    Mirror (n • E) (n • d) (N^n) (μ^n) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,pow_succ,pow_succ]
    exact ih.add h

end Mirror

/-- If a completion with meromorphic FE also has a different representation,
it too obeys the functional equation. -/
lemma Reflect.transfer (r : Reflect E d N μ A B) {C D : ℂ → ℂ}
    (c : Differentiable ℂ C) (d' : Differentiable ℂ D)
    (eq : ∀ s : ℂ, 1 < s.re → C s = completed E d N s * D s)
    (s : ℂ) : C s * flip D s = μ * flip C s * D s := by
  have cross (s : ℂ) : B s * C s = A s * D s :=
    entire_right (r.db.mul c) (r.da.mul d') (fun z h ↦ by rw [Pi.mul_apply,Pi.mul_apply,eq z h,r.eq z h]; ring) s
  refine entire_unique (c.mul (diff_flip d'))
    (((differentiable_const μ).mul (diff_flip c)).mul d') (z := 0)
    (Eventually.frequently ?_) s
  filter_upwards [r.flip_ne 0, entire_ne r.db (r.ne 2 (by norm_num)) 0] with z hf hb
  have cr : flip B z * flip C z = flip A z * flip D z := by
    rw [flip,flip,flip,flip,← map_mul,← map_mul,cross]
  apply mul_left_cancel₀ (mul_ne_zero hb hf)
  simp only [Pi.mul_apply]
  linear_combination flip B z * flip D z * cross z +
    D z * flip D z * r.fe z - μ * B z * D z * cr
