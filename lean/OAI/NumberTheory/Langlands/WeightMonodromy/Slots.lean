module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.BandDefs
public import OAI.Analysis.Langlands.Square.Basic

/-!
# Finite local slots

The elementary jet data as used in the *finite* signal constructions.
Multi-label and multi-shell requests folded internally by convention.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN NumberField Analysis.Langlands.Square

/-- Finite slots at one place of a Galois field. -/
structure Slots (G : Geo finiteKit) (K : GField) where
  /-- Rectangular jet: order n on every label in J, slope mask J,
  angle mask s, temperature h. Angles implicitly cropped to arc.
  Negative temperatures treated as 0. -/
  box (J : Band K.G) (s : Set Angle) (n : ℕ) (h : ℝ) : Echo G (𝓞 K)

/-- Family of finite slots, for one rational prime, indexed by
field K and p-adic embedding σ. For label g in the band, the
interpretation is to use σ(g(y)) as the unfolded branch. -/
structure Jets (G : Geo finiteKit) (p : ℕ) [Fact p.Prime] where
  slots (K : GField) (σ : K →+* Cp p) : Slots G K

namespace Slots

variable {G : Geo finiteKit} {K : GField} (S : Slots G K)

/-- Layer reading. Usually t nonnegative antitone. -/
def step (J : Band K.G) (s : Set Angle) (n : ℕ) (t : ℕ → ℝ) : Echo G (𝓞 K) :=
  (Finset.range n).sup (fun i => S.box J s (i+1) (t i))

/-- Ramp temperatures. -/
def slope (n : ℕ) (h : ℝ) (i : ℕ) : ℝ := h * (↑(n-i : ℕ) / n)

/-- Staircase ramp with top h. -/
def ramp (J : Band K.G) (s : Set Angle) (n : ℕ) (h : ℝ) : Echo G (𝓞 K) :=
  S.step J s n (slope n h)

lemma slope_anti (n : ℕ) {h : ℝ} (hh : 0 ≤ h) : Antitone (slope n h) := by
  intro i j le
  apply mul_le_mul_of_nonneg_left _ hh
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left le _) (by positivity)

lemma slope_nonneg (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : 0 ≤ slope n h i := by
  unfold slope; positivity

lemma slope_zero {n : ℕ} (hn : n ≠ 0) (h : ℝ) : slope n h 0 = h := by simp [slope, hn]

lemma slope_le (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : slope n h i ≤ h := by
  by_cases hn : n = 0
  · simp [slope, hn, hh]
  exact (slope_anti _ hh (Nat.zero_le i)).trans_eq (slope_zero hn _)

end Slots

end OAI.NumberTheory.Langlands.WeightMonodromy
