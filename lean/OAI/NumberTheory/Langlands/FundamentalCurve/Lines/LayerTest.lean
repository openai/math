module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace
import OAI.NumberTheory.Langlands.Profile.ProfileCover

/-! # Testing containment in a negative line -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines

open ArithmeticIntersections Arith Tint
open scoped Ac
open Form

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    {R : Arith} (L : Lines G R)

/-- Reaching depth on layers suffices to reach full depth. -/
theorem layerTest [SecondCountableTopology G] (p : Profile G)
    (X : R.C) [IsBundle X] (V : Sb X)
    (h : ∀ (U : Profile.Cell G), 0 < U.size → ∀ s > 0, U.layer s ≤ p →
      V ≤ eclipse (L.negative (U.layer s)) ⊤) :
    V ≤ eclipse (L.negative p) ⊤ := by
  let B := Bundle.of X
  let C (q : Profile G) : Sb X := eclipse (L.negative q) ⊤
  have approx {ε : ℝ} (he : 0 < ε) : ∃ b ≤ p, V ≤ C b ∧ p.mass - b.mass < ε := by
    refine p.cover_by_layers _ ?_ ?_ ?_ he
    · simp [C]
    · intro a b ha hb
      unfold C
      rw [top_glb (L.negative_le _) (L.negative_le _) (L.negative_sup a b)]
      exact le_inf ha hb
    · intro U s hs hU
      rcases U.size_nonneg.eq_or_lt with z|z
      · have m : (U.layer s).mass = 0 := by rw [U.mass_layer hs.le, ← z, zero_mul]
        have e : L.negative (U.layer s) = 0 := by
          refine (L.negative_le _).antisymm ?_
          rw [← L.negative_zero, L.negative_le_iff]
          exact ((U.layer s).mass_eq_zero_iff.mp m).mono fun _ h => h.le
        simp [C, e]
      · exact h U z s hs hU
  let W := C p ⊔ V
  have hc (q) : B.fiber (C q) = ⊤ := by
    unfold C
    rw [B.eclipse_top (L.negative_le _), B.fiber_dark (L.negative_le _)]
  have hw : B.fiber W = ⊤ := by unfold W; rw [Bundle.fiber_sup, hc, top_sup_eq]
  have rk (q) : R.rk (C q).obj = R.rk W.obj := by
    erw [← B.rank_fiber, ← B.rank_fiber, hc, hw]
  have d (q) : R.deg (C q).obj = R.deg X + -q.mass * R.rk X := by
    unfold C
    rw [B.eclipse_top (L.negative_le _), B.deg_dark (L.negative_le _), L.deg_negative]; rfl
  suffices C p = W by
    change V ≤ C p
    rw [this]
    exact le_sup_right
  refine R.eq_of_le_of_deg le_sup_left (rk p) (le_of_forall_pos_le_add fun ε he => ?_)
  have hn := R.rk_nonneg X
  obtain ⟨q, hql, hq, eq⟩ := approx (div_pos he (show 0 < R.rk X + 1 by linarith))
  have hle : W ≤ C q := sup_le (Tint.of_le (L.negative_anti hql) (L.negative_le _) _) hq
  refine (R.deg_le_of_le hle (rk q).symm).trans ?_
  rw [d, d]
  rw [lt_div_iff₀ (by linarith : 0 < R.rk X + 1)] at eq
  linarith [Profile.mass_le_mass hql]

theorem layerTest_reduce [SecondCountableTopology G] (p : Profile G)
    {X : R.C} (U V : Sb X) [IsBundle U.quot]
    (h : ∀ (D : Profile.Cell G) (hD : 0 < D.size), ∀ s > 0, D.layer s ≤ p →
      ((L.box D hD).reduce 0 s).sub V ≤ ((L.box D hD).reduce 0 s).sub U) :
    V ≤ U ⊔ eclipse (L.negative p) ⊤ := by
  have iff (a : R.UnitForm) :
      V ≤ U ⊔ eclipse a ⊤ ↔ U.proj.push V ≤ eclipse a ⊤ := by
    have e : U.proj.push (eclipse a ⊤) = eclipse a ⊤ := by
      rw [← eclipse_push, Mor.push_top, U.proj_epic.range]
    rw [sup_comm, ← e, Mor.push_le_iff, Mor.pull_push, U.ker_proj]
  rw [iff]
  refine L.layerTest p _ _ ?_
  intro D hD s hs hl
  have r := h D hD s hs hl
  rwa [reduce_le, bar, width, sub_zero, max_eq_left hs.le, L.negative_box D hD hs.le,
    iff] at r

end OAI.NumberTheory.Langlands.FundamentalCurve.Lines
