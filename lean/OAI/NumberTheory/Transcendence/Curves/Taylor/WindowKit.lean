module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import OAI.NumberTheory.Transcendence.Curves.Cover.Branch
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.Basic

/-!
# Adelic window estimates: interface

See `Window` for the local hypotheses and bounds at one center, and `WindowKit`
for how the constants are controlled.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open PowerSeries LaurentSeries Arith Real

variable {L : Line qbar}

/-- Bounds at one place v, centered at c, with parameter loss. -/
structure Window (A : Cover L) (c : qbar) (v : Emb qbar) (loss : ℝ) : Prop where
  nonneg : 0 ≤ loss

  /-- All jets of sections with controlled poles. -/
  clearing {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
      (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + r + 1) * loss) * A.spectral v.hom (L.d ^ r • x)

  /-- Reverse estimate, with just n+1 coefficients. -/
  bound {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {M : ℝ} (hM : 0 ≤ M) (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M) :
    A.spectral v.hom x ≤ exp (((n : ℝ) + 1) * loss) * M

  /-- Leading Puiseux coefficients over punctures (including infinity).
  No dependence on exponent or ramification index. -/
  puncture {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
      {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
      (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
      (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp (((n : ℝ) + 1) * loss) * A.spectral v.hom x

namespace Window

variable {A : Cover L} {c : qbar} {v : Emb qbar} {loss : ℝ}
variable (h : A.Window c v loss) {n : ℕ} {x : A}
include h

theorem coeff_le (hx : x ∈ A.W n) (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + 1) * loss) * A.spectral v.hom x := by
  simpa using h.clearing (r := 0) (x := x) (n := n) (by simpa) p i

theorem jets_le (hx : x ∈ A.W n) (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp (((n : ℝ) + m) * loss) * A.spectral v.hom x := by
  refine (h.coeff_le hx i.1 i.2.val).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.nonneg)) (spectral_nonneg ..))
  exact_mod_cast (show n + i.2.val + 1 ≤ n + m by omega)

theorem mono {l : ℝ} (hl : loss ≤ l) : A.Window c v l where
  nonneg := h.nonneg.trans hl
  clearing hx p i := (h.clearing hx p i).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) (spectral_nonneg ..)
  bound hx _ hM hj := (h.bound hx hM hj).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) hM
  puncture hx _ hz _ he _ hj p := (h.puncture hx hz he hj p).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) (spectral_nonneg ..)

theorem extend (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp ((2 * (n : ℝ) + m + 1) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + m) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.jets_le hx m i).trans (mul_le_mul_of_nonneg_left (h.bound hx hM hj) (exp_nonneg _))

theorem leading (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
    {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
    (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
    (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp ((2 * (n : ℝ) + 2) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + 1) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.puncture hx hz he hj p).trans
    (mul_le_mul_of_nonneg_left (h.bound hx hM hm) (exp_nonneg _))

end Window

/-- Uniform losses for a fixed line and any fixed finite set of centers.
Mean logarithmic in the splitting budget. Individual losses at infinity
bounded independently of splitting budget. -/
class WindowKit : Prop where
  family (L : Line qbar) (Z : Finset qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ {A : Cover L}, A.SplittingBudget g →
        ∀ v, A.Window c v (loss v)

theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩

end OAI.NumberTheory.Transcendence.Curves.Cover
