module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Gauge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Sail
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Run
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Rules
public import OAI.ArithmeticGeometry.Langlands.FF.Witt

/-!
# Extraction interface

Realize sections and moving approximate sections, after paying by
weight and width and adding a small extra fee (`pad`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open Filter ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC

/-- Large stages at fixed precision ratio. -/
def large (K : ℕ) : Filter Stage :=
  comap Stage.m atTop ⊓ principal {s | s.b = K*s.m}

lemma large_iff {K : ℕ} {P : Stage → Prop} :
    (∀ᶠ s in large K, P s) ↔ ∃ m₀, ∀ s, m₀ ≤ s.m → s.b = K*s.m → P s := by
  rw [large, eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,fun s hs => h _ hs s rfl⟩
  · rintro ⟨m,h⟩
    exact ⟨m, by rintro _ hs s rfl; exact h s hs⟩

lemma large_b (K : ℕ) : ∀ᶠ s in large K, s.b = K*s.m :=
  large_iff.mpr ⟨0, fun _ _ => id⟩

lemma large_top (K : ℕ) : Tendsto Stage.m (large K) atTop :=
  tendsto_comap.mono_left inf_le_left

/-- Small linear fee to absorb costs at both ends. -/
def pad (δ : ℝ) (s : Stage) : ℕ := ⌈δ * s.m⌉₊

def span (s : Stage) : Side → ℕ
  | .terminal => s.m
  | .center => 0

def σ (p : ℕ) (s : Stage) (a : Side) : ℝ :=
  (s.cutoff p a : ℝ)⁻¹

variable {p : ℕ} [Fact p.Prime]

lemma cutoff_pos (s : Stage) (a : Side) : 0 < s.cutoff p a := by
  cases a
  · exact s.terminal_pos p
  · exact s.center_pos

lemma σ_pos (s : Stage) (a : Side) : 0 < σ p s a :=
  inv_pos.mpr (by exact_mod_cast cutoff_pos s a)

lemma σ_le (s : Stage) (a : Side) : σ p s a ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast cutoff_pos s a)

lemma σ_terminal_le (s : Stage) : σ p s .terminal ≤ σ p s .center := by
  simp only [σ, Stage.cutoff, ← one_div]
  apply one_div_le_one_div_of_le
  · exact_mod_cast s.center_pos
  · exact_mod_cast (show s.center ≤ s.terminal p from
      (Nat.pow_le_pow_right s.m_pos (by decide : 16 ≤ 32)).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Fact.out : p.Prime).pos)))

variable [Theory] [WittData]

def chip : AinfC p →+* Plus p := B.ofWitt ..

/-- z represents x at one end. -/
def Rep (s : Stage) (a : Side) (z : AinfC p) (x : Plus p) : Prop :=
  G (σ p s a) (chip z - x) (s.b + 1)

structure Packed (w : Grade) (x : Plus p) (s : Stage) (k : ℕ) (a : Side) : Prop where
  bound : G (σ p s a) ((p : Plus p)^k * x) (1 - w.slope * span s a)
  rep (u : ℕ) (hu : w.slope * span s a ≤ u) :
    ∃ z, Rep s a z ((p : Plus p)^(u+k) * x)

/-- Cost and order conditions for realizing a moving section, before
adding the extra fee. -/
structure Enough (s : Stage) (J N : ℕ) (w : Grade) (u : ℕ) : Prop where
  cost : w.slope * s.m ≤ u
  order : s.b ≤ (u : ℝ) - w.slope * s.m + (N+1)*(J-1)*s.m

variable (p) in
structure Extraction : Prop where
  static {w : Grade} {x : Plus p} (hx : Eig w x)
      (K : ℕ) (δ : ℝ) (hd : 0 < δ) (a : Side) :
    ∀ᶠ s in large K, Packed w x s (pad δ s) a
  dynamic {b : Band p} {w : Grade} {N : ℕ} {f : Gp p → Plus p} (h : Sail b w N f)
      (K : ℕ) (δ : ℝ) (hd : 0 < δ) (J : ℕ) (hJ : 2 ≤ J) :
    ∀ᶠ s in large K, ∀ (R : Scene p s J) (u), Enough s J N w u →
      ∃ z, R.drift.T.AinfFn z ∧ ∀ x g, R.Good x g →
        Rep s .terminal (z x) ((p : Plus p)^(u + pad δ s) * f g)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
