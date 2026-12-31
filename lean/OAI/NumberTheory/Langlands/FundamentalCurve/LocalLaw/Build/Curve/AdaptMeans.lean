module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Localizer.Localization
import Mathlib.Tactic.Linarith

/-!
# Continuous adaptive parameters in testing means
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology Set
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {m : Mean X} {p : X → ℝ} {a b : ℝ}

structure Curve (p : X → ℝ) (a b : ℝ) (F : ℝ → X → ℝ) : Prop where
  cp : Continuous p
  range (x) : p x ∈ Icc a b
  continuous : Continuous fun z : Icc a b × X => F z.1 z.2

namespace Curve

variable {F : ℝ → X → ℝ} (H : Curve p a b F)

include H

omit [CompactSpace X] in
theorem fix {y} (hy : y ∈ Icc a b) : Continuous (F y) :=
  H.continuous.comp (show Continuous (fun x => (⟨y,hy⟩,x)) from
    continuous_const.prodMk continuous_id)

omit [CompactSpace X] in
theorem diag : Continuous (fun x => F (p x) x) :=
  H.continuous.comp ((H.cp.subtype_mk H.range).prodMk continuous_id)

theorem tube {ε : ℝ} (he : 0 < ε) {y} (hy : y ∈ Icc a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc a b, |t - y| < δ → ∀ x, |F t x - F y x| < ε := by
  let z : Icc a b := ⟨y,hy⟩
  have big : ({z} ×ˢ (univ : Set X)) ⊆ {r : Icc a b × X | |F r.1 r.2 - F y r.2| < ε} := by
    rintro ⟨_,_⟩ ⟨(rfl : _ = z),-⟩; simpa [z]
  have op := (H.continuous.sub ((H.fix hy).comp continuous_snd)).abs
  obtain ⟨_,_,u,-,s,t,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt op continuous_const) big

  obtain ⟨δ,k,l⟩ := Metric.isOpen_iff.mp u z (s (mem_singleton _))
  refine ⟨δ,k, fun q hq hx x => @h (⟨q,hq⟩,x) ⟨l ?_, t trivial⟩⟩
  simpa [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,z]

private theorem upper
    (zero : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ y ∈ Icc a b,
      m.expect (fun x => φ (p x) * F y x) = 0) :
    m.expect (fun x => F (p x) x) ≤ 0 := by
  let D := fun g : X → ℝ => m.expect (fun x => g x * F (p x) x)
  have h : Localizer m p D := by
    constructor
    · intro _ _ _ _ _ _ _
      unfold D; rw [← Mean.expect_add]
      exact le_of_eq (m.congr fun x => add_mul ..)
    obtain ⟨K,h⟩ := (isCompact_range H.diag).bddAbove
    refine ⟨max K 0, le_max_right .., ?_⟩
    intro f g pf pg _ fg
    unfold D
    rw [← Mean.expect_const_mul,← Mean.expect_add]
    have u := pf.continuous H.cp
    have v := pg.continuous H.cp
    refine m.mono (v.mul H.diag)
      ((u.mul H.diag).add ((v.sub u).const_mul _)) ?_
    intro x
    rw [← sub_le_iff_le_add', ← sub_mul,mul_comm (max K _)]
    exact mul_le_mul_of_nonneg_left ((h (mem_range_self x)).trans (le_max_left ..))
      (sub_nonneg.mpr (fg x))

  suffices D (fun _ => 1) ≤ 0 by simpa [D]
  refine h.vanishes H.cp H.range ?_ _ (.const _) (fun _ => zero_le_one)
  intro ε he y hy
  obtain ⟨δ,k,h⟩ := H.tube he hy
  refine ⟨δ,k,?_⟩
  intro g pg g0 cut
  have c := pg.continuous H.cp
  have e : m.expect (fun x => g x * F y x) = 0 := by
    obtain ⟨φ,cf,rfl⟩ := pg.factor
    exact zero φ cf y hy
  unfold D
  rw [← sub_zero (m.expect _), ← e, ← Mean.expect_sub]
  refine m.mono ((c.mul H.diag).sub (c.mul (H.fix hy)))
    ((Localizer.toll_continuous _).comp c) ?_
  intro x
  rw [← mul_sub,Localizer.toll,mul_comm ε]
  refine le_add_of_le_of_nonneg ?_ (le_min (g0 x) he.le)
  rcases (g0 x).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (abs_lt.mp (h _ (H.range x) (cut x e) x)).2.le (g0 x)


theorem expect_zero
    (zero : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ y ∈ Icc a b,
      m.expect (fun x => φ (p x) * F y x) = 0) :
    m.expect (fun x => F (p x) x) = 0 := by
  apply le_antisymm (H.upper zero)
  rw [← neg_nonpos, ← Mean.expect_neg]
  have h : Curve p a b (fun y x => -F y x) := ⟨H.cp,H.range,H.continuous.neg⟩
  refine h.upper fun φ c y hy => ?_
  simp [Mean.expect_neg, zero _ c _ hy]

end Curve
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
