module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Domains for uniform price estimates

Numerical compactness data on the folded clocks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

variable {Leg : Type}

/-- An envelope for weather estimates. Keep compactness in clock data,
with strict *internal* margins, ignoring orders: these constants do
not have to depend on the donor. Other, donor-local, estimates may use
`Strict`. The single small parameter `σ` controls other compactness
requirements (velocity, spanning bounds). -/
structure Domain (c : ClockData Leg) where
  K : Set c.Color
  σ : ℝ

variable {c : ClockData Leg}

namespace Domain

structure Good (D : Domain c) : Prop where
  pos : 0 < D.σ
  compact : IsCompact D.K
  basic : ∀ t ∈ D.K, c.Basic t

def Strict (D : Domain c) (p : ℕ) (ord : List Leg) : Prop :=
  ∀ t ∈ D.K, c.Strict ord t ∧ c.Spread (Real.log p) t

end Domain

/-- For the full plate: a positive reference width on every color, spanning
all panel widths with quantitative witnesses. This can hold at a basis even
before specifying the enclosing domain or order. -/
structure Load (c : ClockData Leg) (σ : ℝ) {I : Type*} [Fintype I]
    (cols : I → c.Color) (h : I → ℚ) : Prop where
  base : ∀ i, σ ≤ h i
  total : σ * ∑ i, (h i : ℝ) ≤ 1
  /-- lifts of unit panel vectors -/
  lift : ∀ j : c.Panel, ∃ u : I → ℝ, c.span (c.polar cols u) j = 1 ∧
    (∀ k, k ≠ j → c.span (c.polar cols u) k = 0) ∧ ∀ i, σ * |u i| ≤ h i

variable {I : Type*} [Fintype I] {cols : I → c.Color} {h : I → ℚ} {σ τ : ℝ}

lemma Load.single [DecidableEq Leg] (H : Load c σ cols h) (j) :
    ∃ u, c.span (c.polar cols u) = Pi.single j 1 ∧ ∀ i, σ * |u i| ≤ h i := by
  obtain ⟨u,a,b,d⟩ := H.lift j
  refine ⟨u, funext fun k => ?_, d⟩
  by_cases hj : k = j
  · subst k; simpa using a
  · simpa [hj] using b k hj

lemma Load.down (H : Load c σ cols h) (hσ : 0 ≤ σ) (hτσ : τ ≤ σ) :
    Load c τ cols h where
  base i := hτσ.trans (H.base i)
  total := (mul_le_mul_of_nonneg_right hτσ
    (Finset.sum_nonneg fun i _ => hσ.trans (H.base i))).trans H.total
  lift j :=
    let ⟨u,a,b,d⟩ := H.lift j
    ⟨u,a,b,fun i => le_trans (mul_le_mul_of_nonneg_right hτσ (abs_nonneg _)) (d i)⟩

namespace Load
variable (H : Load c σ cols h) (pos : 0 < σ)
include H pos

lemma width_pos (i) : 0 < h i := by exact_mod_cast pos.trans_le (H.base i)

lemma width_sum (i : I) : σ ≤ ∑ j, (h j : ℝ) :=
  (H.base i).trans (Finset.single_le_sum (f := fun j => (h j : ℝ))
    (fun j _ => pos.le.trans (H.base j)) (Finset.mem_univ i))

lemma full [DecidableEq Leg] (j) {w : ℝ} (hw : σ ≤ w) :
    ∃ u, c.span (c.polar cols u) = Pi.single j 1 ∧ ∀ i, |u i| ≤ w * (σ⁻¹^2 * h i) := by
  obtain ⟨u,e,b⟩ := H.single j
  refine ⟨u,e, fun i => ?_⟩
  have hn := pos.le.trans (H.base i)
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (mul_nonneg (sq_nonneg _) hn))
  apply le_of_mul_le_mul_left _ pos
  refine (b i).trans ?_
  simp [sq, ← mul_assoc, pos.ne']

/-- A lift of any additional costume vector at small size.
The cost bound does not depend on the palette length. -/
lemma lift_vector [Fintype Leg] (v : c.Panel → ℝ) {r : ℝ}
    (hr : 0 < r) (cheap : r * ∑ j, |v j| ≤ σ) :
    ∃ u, c.span (c.polar cols u) = v ∧ ∀ i, |r * u i| ≤ h i := by
  classical
  choose U e b using H.single
  refine ⟨∑ j, v j • U j, ?_, fun i => ?_⟩
  · ext k
    simp [e, Pi.single_apply, -Fintype.sum_sum_type]
  · rw [abs_mul, abs_of_pos hr, Finset.sum_apply]
    apply le_of_mul_le_mul_left _ pos
    apply le_trans _ (mul_le_mul_of_nonneg_right cheap (pos.le.trans (H.base i)))
    rw [mul_left_comm, mul_assoc r]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) pos.le)
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (b j i) (abs_nonneg _)

end Load

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
