module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Arc
public import OAI.NumberTheory.RankCircuits.XL.Cross.Totals
import Mathlib.Data.Rat.Floor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

variable {x y : P}

theorem arc_std : Arc ∞ o₀ o₁ := arc_infty.mpr zero_lt_one

/-- Arc inside the positive half-line. -/
theorem arc_short :
    Arc o₀ x o₁ ↔ Arc ∞ o₀ x ∧ Arc ∞ x o₁ := by
  constructor
  · intro h
    -- 0, x, 1, ∞
    exact ⟨(h.trans arc_std.rot).rot.rot, (arc_std.rot.rot.trans h.rot.rot).rot⟩
  · rintro ⟨l,r⟩
    -- x, 1, ∞ and x, ∞, 0
    exact (r.rot.trans l.rot.rot).rot.rot

/-- Not adjacent in the Farey graph. -/
def Apart (x y : P) : Prop :=
  ∀ γ : SG, sgQ γ • y = ∞ → sgQ γ • x ≠ o₀

private def Strip (x y : P) : Prop :=
  Arc o₀ x o₁ ∧ y = ∞

private theorem arrival (h : x ≠ y) (ha : Apart x y) :
    ∃ γ : SG, Strip (sgQ γ • x) (sgQ γ • y) := by
  obtain ⟨b, hb⟩ := exists_sgQ_infty y
  let a := b⁻¹
  have hay : sgQ a • y = ∞ := by rw [← hb, map_inv, inv_smul_smul]
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
    (show sgQ a • x ≠ ∞ from fun e => h (smul_left_cancel _ (e.trans hay.symm)))
  let t : SG := ⟨!![1,-⌊z⌋;0,1], by simp⟩
  have ey : sgQ (t * a) • y = ∞ := by
    rw [map_mul, mul_smul, hay, QG.smul_infty_eq]; exact Int.cast_zero
  have ex : sgQ (t * a) • x = ((Int.fract z : ℚ) : P) := by
    rw [map_mul, mul_smul, ← hz, QG.smul_coe]
    change ratio (↑(1:ℤ) * z + ↑(-⌊z⌋)) (↑(0:ℤ) * z + ↑(1:ℤ)) = _
    simp [Int.fract, sub_eq_add_neg]
  refine ⟨_, ?_, ey⟩
  have hp := ha _ ey
  rw [ex] at hp ⊢
  rw [arc_short, arc_infty, arc_infty]
  exact ⟨(Int.fract_nonneg z).lt_of_ne
    (fun e => hp (OnePoint.coe_eq_coe.mpr e.symm)), Int.fract_lt_one _⟩

private theorem unit_strip (z : ℚ) (h : Arc o₀ z o₁) : ⌊z⌋ = 0 := by
  rw [arc_short, arc_infty, arc_infty] at h
  exact Int.floor_eq_zero_iff.mpr ⟨h.1.le,h.2⟩

private theorem bottom (hs : Strip x y) (γ : SG)
    (h : Strip (sgQ γ • x) (sgQ γ • y)) :
    γ 1 0 = 0 ∧ γ 0 0 * γ 1 1 = 1 := by
  have hc := h.2
  rw [hs.2, QG.smul_infty_eq, sgQ_m, sg_c, Int.cast_eq_zero] at hc
  exact ⟨hc, by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using γ.property⟩

private theorem overlap_one (hs : Strip x y) (γ : SG)
    (h : Strip (sgQ γ • x) (sgQ γ • y)) (ha : γ 0 0 = 1) : γ = 1 := by
  have ⟨hc, had⟩ := bottom hs γ h
  rw [ha, one_mul] at had
  have hx := (arc_short.mp hs.1).2
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx.ne.symm
  have e : sgQ γ • (z : P) = ((z + γ 0 1 : ℚ) : P) := by
    simp [QG.smul_coe, ha, hc, had]
  rw [e] at h
  have hb := unit_strip _ h.1
  rw [Int.floor_add_intCast, unit_strip _ hs.1, zero_add] at hb
  apply sgQ_injective
  rw [map_one]
  ext <;> simp [ha,hb,hc,had]

private theorem neg_on_peel (γ : SG) (u : P) :
    sgQ (-γ) • u = sgQ γ • u := by
  have e : sgQ (-γ) = QG.scalar (-1) * sgQ γ := by
    ext <;> simp
  rw [e, mul_smul, QG.scalar_smul]

private theorem overlap (hs : Strip x y) (γ : SG)
    (h : Strip (sgQ γ • x) (sgQ γ • y)) : γ = 1 ∨ γ = -1 := by
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (bottom hs γ h).2) with ha|ha
  · exact .inl (overlap_one hs γ h ha)
  · exact .inr (neg_eq_iff_eq_neg.mp (overlap_one hs (-γ)
      (by rw [neg_on_peel, neg_on_peel]; exact h) (by simp [ha])))

private theorem totals_at (hs : Strip x y) :
    Totals (fun γ : SG => tick (Strip (sgQ γ • x) (sgQ γ • y))) 2 := by
  classical
  have hne : (1 : SG) ≠ -1 := by
    intro e
    have := congrArg (fun z : SG => z 0 0) e
    norm_num at this
  have h (γ : SG) (hγ : tick (Strip (sgQ γ • x) (sgQ γ • y)) ≠ 0) :
      γ ∈ ({1, -1} : Finset SG) := by
    simpa using overlap hs γ ((tick_ne_zero _).mp hγ)
  simpa [hne, neg_on_peel, hs] using Totals.on_finset _ _ h

private theorem strip_totals (h : x ≠ y) (ha : Apart x y) :
    Totals (fun γ : SG => tick (Strip (sgQ γ • x) (sgQ γ • y))) 2 := by
  obtain ⟨g,hs⟩ := arrival h ha
  apply ((totals_at hs).equiv (Equiv.mulRight g⁻¹)).congr
  intro γ
  simp [mul_smul]

/-- Strict crossing of 0→∞ going towards the third vertex 1. -/
def Tip (x y : P) : Prop :=
  Arc ∞ x o₀ ∧ y = o₁

private theorem strip_twist :
    Strip (sgQ twist • x) (sgQ twist • y) ↔ Tip x y := by
  unfold Strip Tip
  have e : sgQ twist • y = ∞ ↔ y = o₁ :=
    ⟨fun h => smul_left_cancel _ (h.trans twist_one.symm), fun h => h.symm ▸ twist_one⟩
  rw [e, ← arc_map (a := ∞) (sgQ twist), twist_infty, twist_zero]

/-- Corner count. -/
theorem tip_totals (h : x ≠ y) (ha : Apart x y) :
    Totals (fun γ : SG => tick (Tip (sgQ γ • x) (sgQ γ • y))) 2 := by
  apply ((strip_totals h ha).equiv (Equiv.mulLeft twist)).congr
  intro γ
  simp [mul_smul, strip_twist]

end OAI.NumberTheory.RankCircuits.XL.Cross
