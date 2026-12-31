module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate.PlateFund
public import OAI.NumberTheory.Langlands.Probe.Angles

/-!
# Plate budget: choice of coordinates

We chose real-part −1 for pricing and start at exponent zero.
Small height h works because for the left box, which still
lies to the left of exponent 1 even after mesh slack, this is
an almost-real-boundary pricing. On the right we can put a box
as far as we wish. And mesh step can be chosen after h.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Probe Panel

namespace Plate

variable {ι : Type}

/-- Layout: step and top, for all paddings. -/
public structure Layout (d : ι → ℕ) where
  step : ℚ
  pos : 0 < step
  top : ℕ
  fits : ∀ i, d i ≤ top

namespace Layout

variable {d : ι → ℕ} (a : Layout d)

public abbrev field (pad : ι → ℕ) : Panel d where
  lo i := -(pad i : ℤ)
  hi _ := a.top
  fits i := by have := a.fits i; omega

public abbrev zoom : Zoom ι :=
  ⟨fun _ => a.step, 0, fun _ => a.pos⟩

def param (h : ℚ) := a.zoom.param (fun _ => z h)

lemma re (h) (i) : (a.param h i).re = -1 / a.step := by
  simp [param, zoom, Zoom.param_apply, Complex.div_ratCast_re]

lemma im (h) (i) : (a.param h i).im = h / (a.step : ℝ) := by
  simp [param, zoom, Zoom.param_apply, Complex.div_ratCast_im]

variable [Fintype ι]

public abbrev Plans (h : ℚ) : Prop :=
  ∀ pad, ∃ b, Planned (a.field pad) a.zoom (fun _ => z h) b

variable (d)

public def c : ℝ := 1000 * (dim d + 1)
public lemma c_pos : 0 < c d := by unfold c; positivity

lemma tiny {t : ι → ℝ} (h : ∀ i, t i ≤ (c d)⁻¹) :
    (∑ i, d i * t i) + drift ≤ 1/100 := by
  have m : ∑ i, d i * t i ≤ (1/1000 : ℝ) := calc
    _ ≤ ∑ i, d i * (c d)⁻¹ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, div_le_iff₀ (c_pos d)]
      unfold c dim
      linarith
  unfold drift
  linarith

lemma degree (i) : d i ≤ dim d :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)

variable {d} [MeshAPI] [BoxedAPI] [ComparisonAPI] {h : ℚ}

public lemma get (pos : 0 < h)
    (left : (h : ℝ) * c d + dim d * a.step ≤ 1)
    (right : (h : ℝ) * c d + dim d * a.step ≤ a.top * (a.step : ℝ) - 1)
    (fine : a.step ≤ (h : ℝ) / (table d).height drift) :
    a.Plans h := by
  intro pad
  have sp : 0 < (a.step : ℝ) := by exact_mod_cast a.pos
  have high : ∀ i, (table d).height drift ≤ (a.param h i).im := by
    intro i
    rw [im]
    exact (le_div_iff₀ sp).mpr
      ((le_div_iff₀' ((table d).height_pos drift)).mp fine)
  have up : a.param h ∈ upper :=
    fun i => ((table d).height_pos drift).trans_le (high i)
  refine plan _ _ _ (fun i => by simp [pos]) ?_ high
  change Framed _ (a.param h)
  refine ⟨up, ?_, ?_⟩
  · intro x hx
    apply tiny d
    intro i
    apply angle_far' (up i) (c_pos d)
    change (x i : ℝ) + _ ≤ _
    rw [im, re]
    have le : (x i : ℝ) ≤ dim d := by
      have g := degree d i
      exact_mod_cast ((hx i).2.trans (by change -(pad i : ℤ) + _ ≤ _; omega) : x i ≤ dim d)
    rw [← mul_div_assoc, ← neg_div, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ sp]
    linarith [mul_le_mul_of_nonneg_right le sp.le]
  · apply tiny d
    intro i
    apply angle_far (up i) (c_pos d)
    rw [im, re, ← mul_div_assoc, ← sub_le_iff_le_add, ← sub_div]
    change _ ≤ (((a.top:ℤ) - d i : ℤ):ℝ)
    push_cast
    have g : (d i : ℝ) ≤ dim d := by exact_mod_cast degree d i
    rw [div_le_iff₀ sp]
    linarith [mul_le_mul_of_nonneg_right g sp.le]

variable (d)

public theorem availability :
    ∃ δ : ℚ, 0 < δ ∧ ∀ h ∈ Set.Ioc 0 δ, ∀ ε : ℚ, 0 < ε →
      ∃ g : Layout d, g.step ≤ ε ∧ g.Plans h := by
  obtain ⟨δ,p,l⟩ := exists_rat_btwn (div_pos (show (0:ℝ) < 1/2 by norm_num) (c_pos d))
  refine ⟨δ, by exact_mod_cast p, ?_⟩
  rintro h ⟨pos,hδ⟩ ε hp
  have small := (le_div_iff₀ (c_pos d)).mp ((Rat.cast_le.mpr hδ).trans l.le)
  have hp' := (table d).height_pos drift
  obtain ⟨s,sp,ss⟩ := exists_rat_btwn
    (show 0 < min (ε : ℝ) (min ((1/2)/(dim d+1)) (h / (table d).height drift)) by positivity)
  obtain ⟨se,sd,sh⟩ : (s:ℝ) ≤ ε ∧ s ≤ (1/2:ℝ)/(dim d+1) ∧
      s ≤ h / (table d).height drift := by simpa only [le_min_iff] using ss.le
  obtain ⟨n,hn⟩ := exists_nat_gt (2/(s:ℝ)+dim d)
  have le : dim d ≤ n := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans hn.le
  have m : dim d * (s:ℝ) ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at sd
    linarith
  let g : Layout d := ⟨s,by exact_mod_cast sp,n, fun i => (degree d i).trans le⟩
  have d2 : (h : ℝ) * c d + dim d * s ≤ 1 := by linarith
  have d3 : (2 : ℝ) ≤ n * (s : ℝ) :=
    (div_le_iff₀ sp).mp ((le_add_of_nonneg_right (by positivity)).trans hn.le)
  exact ⟨g, Rat.cast_le.mp se, get g pos d2 (d2.trans (by change 1 ≤ n * (s : ℝ) - 1; linarith)) sh⟩

end Layout
end Plate

open Plate

/-- Finite grids on a single pencil. -/
public theorem gridAPI [MeshAPI] [BoxedAPI] [ComparisonAPI] : GridAPI where
  availability d := by
    obtain ⟨δ,p,form⟩ := Layout.availability (one d)
    refine ⟨δ,p,fun h hh ε hp => ?_⟩
    obtain ⟨g,small,plans⟩ := form h hh ε hp
    let a (pad) b : Plate d pad := ⟨g.step,g.pos,g.top,g.fits (),b⟩
    have ok pad : ∃ b, (a pad b).Ready h := by
      obtain ⟨b,r⟩ := plans (fun _ => pad)
      exact ⟨b, ready_of_planned _ r⟩
    obtain ⟨b,r⟩ := ok 0
    exact ⟨_, small, r, ok⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
