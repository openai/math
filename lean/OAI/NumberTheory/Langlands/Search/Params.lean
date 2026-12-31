module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Search parameters

Basic parameters of the Gaussian search. Axes numbered 0 (the distinguished scan-band
axis), 1,..., `g` (extra aperture or jet axes).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open Filter

-- Hide these enormous numbers from reduction (including kernel reduction on closed terms).
private def hidden (n : ℕ) : ℕ := Classical.choose (show ∃ m, m = n from ⟨n, rfl⟩)
private lemma hidden_eq (n : ℕ) : hidden n = n :=
  Classical.choose_spec (show ∃ m, m = n from ⟨n, rfl⟩)

/-- Logarithm (base 2) of the reference size. -/
public def B (n : ℕ) : ℕ := hidden (2 ^ n)
/-- Reference size. -/
public def N (n : ℕ) : ℕ := hidden (2 ^ B n)
/-- Large deviation threshold. -/
public def T (g n : ℕ) : ℕ := hidden (N n ^ (100 * (g + 1)))

@[expose] public section

lemma B_eq (n : ℕ) : B n = 2 ^ n := hidden_eq _
lemma N_eq (n : ℕ) : N n = 2 ^ B n := hidden_eq _
lemma T_eq (g n : ℕ) : T g n = N n ^ (100 * (g + 1)) := hidden_eq _

lemma B_pos (n : ℕ) : 0 < B n := by rw [B_eq]; exact pow_pos (by decide) _
lemma N_pos (n : ℕ) : 0 < N n := by rw [N_eq]; exact pow_pos (by decide) _
lemma T_pos (g n : ℕ) : 0 < T g n := by rw [T_eq]; exact pow_pos (N_pos n) _

instance (n : ℕ) : NeZero (B n) := ⟨(B_pos n).ne'⟩
instance (n : ℕ) : NeZero (N n) := ⟨(N_pos n).ne'⟩
instance (g n : ℕ) : NeZero (T g n) := ⟨(T_pos g n).ne'⟩

/-! ### Labels and scale configuration -/

abbrev Ax (g : ℕ) := Fin (g + 1)
abbrev Θ (n : ℕ) := Fin (N n ^ 3)

/-- Number of labels in a single stratum. -/
def copies (g n : ℕ) (a : Ax g) : ℕ :=
  if a = 0 then N n ^ 5 * T g n ^ 2 else N n * T g n ^ 2

abbrev Lab (g n : ℕ) (a : Ax g) := Θ n × Fin (copies g n a)
abbrev Labels (g n : ℕ) := ∀ a, Lab g n a

lemma copies_pos (g n : ℕ) (a : Ax g) : 0 < copies g n a := by
  unfold copies
  split
  · exact mul_pos (pow_pos (N_pos _) _) (pow_pos (T_pos ..) _)
  · exact mul_pos (N_pos _) (pow_pos (T_pos ..) _)

instance (g n : ℕ) (a : Ax g) : NeZero (copies g n a) := ⟨(copies_pos g n a).ne'⟩

structure Cfg (g n : ℕ) where
  /-- Scale indices. -/
  j : Ax g → ℕ
  /-- Constant volume correction. -/
  c : ℝ

def scale (n j : ℕ) : ℕ := B n ^ (10 * (j + 1))

namespace Cfg

variable {g n : ℕ} (p : Cfg g n)

def s (a : Ax g) : ℝ := scale n (p.j a)
def δ : ℝ := p.s 0 / (N n : ℝ) ^ 2
def y0 : ℝ := p.c * p.s 0 / (N n : ℝ) ^ 6
def v (a : Ax g) : ℝ := if a = 0 then p.δ * p.y0 else p.s a / (N n : ℝ) ^ 4

/-- Mean of the simplex bump. -/
def m : ℝ := (∏ a, p.v a) / (g + 2).factorial

/-- Square root of the second moment (not centered). -/
def σ : ℝ := Real.sqrt (2 * p.m / (g + 3 : ℝ))

/-- Gaussian scaling denominator. -/
def Λ : ℝ := T g n * p.m / p.σ

/-- Effective label count on one search axis. -/
def K (a : Ax g) : ℝ := (g + 3 : ℝ) * (T g n : ℝ) ^ 2 / (2 * p.v a)

lemma s_pos (a) : 0 < p.s a := Nat.cast_pos.mpr (pow_pos (B_pos _) _)

lemma δ_pos : 0 < p.δ :=
  div_pos (p.s_pos _) (pow_pos (Nat.cast_pos.mpr (N_pos _)) _)

lemma y0_pos (hc : 0 < p.c) : 0 < p.y0 :=
  div_pos (mul_pos hc (p.s_pos _)) (pow_pos (Nat.cast_pos.mpr (N_pos _)) _)

lemma v_pos (hc : 0 < p.c) (a) : 0 < p.v a := by
  unfold v
  split
  · exact mul_pos p.δ_pos (p.y0_pos hc)
  · exact div_pos (p.s_pos _) (pow_pos (Nat.cast_pos.mpr (N_pos _)) _)

lemma m_pos (hc : 0 < p.c) : 0 < p.m :=
  div_pos (Finset.prod_pos fun _ _ => p.v_pos hc _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma σ_pos (hc : 0 < p.c) : 0 < p.σ := by
  unfold σ
  have := p.m_pos hc
  positivity

lemma Λ_pos (hc : 0 < p.c) : 0 < p.Λ :=
  div_pos (mul_pos (Nat.cast_pos.mpr (T_pos ..)) (p.m_pos hc)) (p.σ_pos hc)

lemma K_pos (hc : 0 < p.c) (a) : 0 < p.K a := by
  have := T_pos g n
  have := p.v_pos hc a
  unfold K
  positivity

lemma σ_sq (hc : 0 < p.c) : p.σ ^ 2 = 2 * p.m / (g + 3 : ℝ) := by
  have := p.m_pos hc
  exact Real.sq_sqrt (by positivity)

end Cfg

/-! ### Setup along an ultrafilter -/

/-- Iterated scale ultrafilter. Axis 0 outermost. -/
def scales : (d : ℕ) → UFrame (Fin d → ℕ)
  | 0 => ⟨pure (fun _ => 0)⟩
  | d + 1 =>
    let P := UFrame.omega.prod (scales d)
    ⟨P.ultra.map (fun z => Fin.cons z.1 z.2)⟩

lemma scales_succ {d : ℕ} {P : (Fin (d + 1) → ℕ) → Prop} :
    (∀ᶠ j in (scales (d + 1)).f, P j) ↔
      ∀ᶠ a in UFrame.omega.f, ∀ᶠ j in (scales d).f, P (Fin.cons a j) := by
  rw [scales]
  rfl

structure Setup (I : Type) where
  U : UFrame I
  g : ℕ
  n : I → ℕ
  c : ℝ
  n_top : Tendsto n U.f atTop
  c_pos : 0 < c

namespace Setup

variable {I : Type} (d : Setup I)

abbrev Ω := (Ax d.g → ℕ) × I

def cfg (w : d.Ω) : Cfg d.g (d.n w.2) := ⟨w.1, d.c⟩

/-- The asymptotic search index. All scale indices are fixed before the input
ultralimit; tests and geometry come from `d.U`, without depending on scales. -/
def W : UFrame d.Ω := (scales (d.g + 1)).prod d.U

def snd : d.W.Reindex d.U := (scales _).prodSnd d.U

@[simp] lemma snd_apply (w : d.Ω) : d.snd w = w.2 := rfl

@[simp] lemma cfg_c (w : d.Ω) : (d.cfg w).c = d.c := rfl
@[simp] lemma cfg_j (w : d.Ω) : (d.cfg w).j = w.1 := rfl

lemma eventually_W {P : d.Ω → Prop} :
    (∀ᶠ w in d.W.f, P w) ↔
      ∀ᶠ j in (scales (d.g + 1)).f, ∀ᶠ i in d.U.f, P (j, i) := Iff.rfl

lemma W_n_top : Tendsto (fun w => d.n w.2) d.W.f atTop :=
  d.n_top.comp d.snd.tendsto

-- Not an instance: `U` is only a projection.
lemma ci_U : d.U.CI := ⟨d.n, d.n_top⟩

instance : d.W.CI := ⟨_, d.W_n_top⟩

end Setup

end

end OAI.NumberTheory.Langlands.Search
