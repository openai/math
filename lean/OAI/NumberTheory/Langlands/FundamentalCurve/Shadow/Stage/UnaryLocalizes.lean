module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryIdeal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.ProfileMonoid.Interpolate

/-! # Gate division on unary charts -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Type} {P : Pool W}

section

variable {M : Type} {m : M → Model k P} (B : Stage m)
variable (i : M) (s : Scores A (m i).R)

private def profiles (l t : G.Pt → ℝ) : Prop :=
  ∃ (x : B.Chart) (g : (m i).Rˣ), B.read i x = ↑g ∧
    (∀ p, l p ≤ s.depth (A.inc p) ↑g) ∧
    (∀ p, -↑(t p) ≤ s.depth (A.inc p) ↑(g⁻¹)) ∧
    ∀ p, A.Wandering p → 0 ≤ s.depth p ↑(g⁻¹)

variable {i s} [s.Play (m i)] [A.Top]
  (strict : ∀ x, s.Strict (B.read i x))
  (supply : ∀ {F U : Set G.Pt} {l t : ℝ},
    IsCompact F → IsOpen U → F ⊆ U → 0 < l → l < t →
    ∃ x, ∃ g : (m i).Rˣ, B.read i x = ↑g ∧ s.LocalDepth F U l t g)
include strict supply

private theorem monoid : ProfileMonoid (B.profiles i s) where
  zero := ⟨1, 1, by simp, by simp, by simp, by simp⟩
  mono := by
    rintro _ _ _ _ ⟨x, g, h, h₁, h₂, h₃⟩ le ge
    exact ⟨x, g, h, fun p => (EReal.coe_le_coe (le p)).trans (h₁ p),
      fun p => (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe (ge p))).trans (h₂ p), h₃⟩
  add := by
    rintro _ _ _ _ ⟨x, g, h, h₁, h₂, h₃⟩ ⟨y, g', k, k₁, k₂, k₃⟩
    have rx := (strict x).rat
    have ry := (strict y).rat
    rw [h] at rx
    rw [k] at ry
    have ih (p) := s.mul.depth p ((s.unit g').rat ry) ((s.unit g).rat rx)
    refine ⟨x*y, g*g', by simp [h, k], fun p => ?_, fun p => ?_, fun p hp => ?_⟩
    · rw [Pi.add_apply, EReal.coe_add]
      exact (add_le_add (h₁ p) (k₁ p)).trans (s.mul.depth _ rx ry)
    · rw [Pi.add_apply, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, EReal.coe_neg, EReal.coe_neg,
        mul_inv_rev]
      exact (add_le_add (k₂ p) (h₂ p)).trans (ih _)
    · rw [mul_inv_rev]
      exact (add_nonneg (k₃ p hp) (h₃ p hp)).trans (ih _)
  spike := by
    intro F U l t hF hU sub hl ht
    obtain ⟨x, g, h, h₁, h₂, h₃⟩ := supply hF hU sub hl ht
    refine ⟨x, g, h, fun p => ?_, fun p => ?_, fun p hp =>
      h₃ _ fun k => hp (Set.image_subset_range _ _ k)⟩
    · by_cases hp : p ∈ F
      · rw [Set.indicator_of_mem hp]
        exact h₁ p hp
      rw [Set.indicator_of_notMem hp, EReal.coe_zero, ← h]
      exact (strict x).ok _
    · by_cases hp : p ∈ U
      · rw [Set.indicator_of_mem hp]; exact h₂ _
      rw [Set.indicator_of_notMem hp, EReal.coe_zero, neg_zero]
      apply h₃
      rintro ⟨q, hq, k⟩
      exact hp (A.inc_injective k ▸ hq)

theorem gate_of_local [G.Top] {F U : Pattern G.Pt} (hf : F.IsCutoff)
    (h : F.Envelope U) : ∃ x, B.Gate i s F U x := by
  obtain ⟨x, g, hx, h₁, h₂, h₃⟩ := (B.monoid strict supply).interpolate F.isCompact hf.continuous
    h.cutoff.continuous F.nonneg (fun _ => Pattern.of_notMem) U.nonneg h.margin
  exact ⟨x, fun p => by rw [hx]; exact h₁ p, g, hx, h₂, h₃⟩

end

namespace Unary

variable {d : Model k P} {M : Type} {B : Stage (fun _ : M => d)}
variable {s : Scores A d.R} {pose : G.Z → M}

variable [s.Play d] (u : B.Unary s pose)
include u

/-- Weak (no surplus) bound is already enough for gate division. -/
theorem dvd_gate {F U} {x y} (hx : B.Gate (pose 1) s F U x)
    (hy : ∀ p, U p ≤ s.depth (A.inc p) (B.read (pose 1) y)) :
    x ∣ y := by
  obtain ⟨-, g, h, h₂, h₃⟩ := hx
  have rx : s.rat ↑(g⁻¹) := (s.unit g).rat (h ▸ u.rat x)
  apply u.dvd h
  refine ⟨s.mul.rat rx (u.rat y), fun p => ?_⟩
  refine le_trans ?_ (s.mul.depth _ rx (u.rat y))
  by_cases k : p ∈ Set.range A.inc
  · obtain ⟨q, rfl⟩ := k
    refine le_trans ?_ (add_le_add (h₂ q) (hy q))
    rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  exact add_nonneg (h₃ p k) ((u.strict y).ok _)

theorem localizes [G.Top] [A.Top] [s.Gates d] : B.Localizes (pose 1) s where
  strict := u.strict
  injective := u.injective
  isUnit := u.isUnit
  gate := B.gate_of_local u.strict u.local_gate
  dvd hx hy := u.dvd_gate hx (hy.le (u.strict _))
