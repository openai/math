module

public import OAI.NumberTheory.Langlands.LatticeModifications.World
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button

import OAI.AlgebraicGeometry.Langlands.TateEval
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! Probing on a slightly-stretched disk. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands
open Berk Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- The button applied over any smaller disk (even in analytic families)
is again a flat arc. -/
theorem Scene.FlatArc.button (x : C.FlatArc A) (z : F.FlatVec S.Rung A)
    (hz : ∀ i, ‖z i‖ < 1) :
    ∃ y : C.FlatArc A, ∀ p, y.eval p = (x.eval p).button (z.atPt p) := by
  open Filter Topology in
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Shape.Depths.const t).Button z :=
      eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds <|
        (continuous_neg.rexp.tendsto 0) (le_mem_nhds (by simpa using hz i))
    obtain ⟨t,hz,ht⟩ := (ev.and self_mem_nhdsWithin).exists
    have ht : 0 < t := ht
    refine ⟨⟨_,(x.tune.button_near (.const ht) hz).flat ht x.flat⟩, fun p => ?_⟩
    exact congrArg Tune.toFramed (x.tune.map_button (.const ht) hz (F.eval p))

variable {G : Ground} {K : FieldOver G}

theorem FieldOver.wide_disk {ι : Type} [Fintype ι] (τ : ι → K.K) (hτ : ∀ i, τ i ≠ 0)
    (r : ι → ℝ) (hr : ∀ i, ‖τ i‖ < r i) (hr' : ∀ i, r i ≤ 1) :
    ∃ (a : K.K) (z : K.FlatVec ι (TateAlg ι K.K)), 0 < ‖a‖ ∧ ‖a‖ < 1 ∧
      (∀ i, ‖z i‖ < r i) ∧
      z.atPt '' {p | ∀ i, pt p (TateAlg.X i) ≤ ‖a‖} = {y | ∀ i, ‖y i‖ ≤ ‖τ i‖} := by
  let f : Option ι → ℝ := fun x => Option.elim x 0 fun i => ‖τ i‖ / r i
  have hp (i) := (norm_nonneg _).trans_lt (hr i)
  obtain ⟨i,hi⟩ := Finite.exists_max f
  obtain ⟨a,ha,ha'⟩ := BLine.exists_norm_between K.K
    (show 0 ≤ f i from hi none) (show f i < 1 from by
      cases i
      · exact zero_lt_one
      · exact (div_lt_one (hp _)).mpr (hr _))
  have ha0 : 0 < ‖a‖ := (hi none).trans_lt ha
  let s (j) := τ j / a
  have hs (j) : ‖s j‖ < r j := by
    rw [show s j = _ from rfl, norm_div, div_lt_iff₀ ha0, mul_comm]
    exact (div_lt_iff₀ (hp j)).mp ((hi (some j)).trans_lt ha)
  let B := TateAlg ι K.K
  let X (j : ι) := Ban.of K.K B (s j • TateAlg.X j)
  have hX (j) : ‖X j‖ < r j :=
    (Ban.norm_of_le _).trans_lt (by simpa [B, norm_smul, TateAlg.norm_X] using hs j)
  let z : K.FlatVec ι B := fun j => ⟨X j,(hX j).le.trans (hr' j)⟩
  refine ⟨a,z,ha0,ha',hX,?_⟩
  have ht (j) : ‖s j‖ * ‖a‖ = ‖τ j‖ := by simp [s,ha0.ne']
  have e p j : (z.atPt p j).val = s j * p (TateAlg.X j) := by
    simp [FlatVec.atPt, z, X]
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩ j
    change ‖(z.atPt p j).val‖ ≤ _
    rw [e,norm_mul,← ht]
    exact mul_le_mul_of_nonneg_left (hp j) (norm_nonneg _)
  · intro y hy
    have nz (j) : s j ≠ 0 := div_ne_zero (hτ j) (norm_pos_iff.mp ha0)
    let u (j) := (y j).val / s j
    have hu (j) : ‖u j‖ ≤ ‖a‖ := by
      unfold u
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (nz j)),mul_comm,ht]
      exact hy j
    refine ⟨TateAlg.eval _ u (fun j => .of_norm_le_one ((hu j).trans ha'.le)),
      fun j => ?_,funext fun j => Subtype.ext ?_⟩
    · change ‖_‖ ≤ ‖a‖
      rw [TateAlg.eval_X]
      exact hu j
    rw [e,TateAlg.eval_X]
    exact mul_div_cancel₀ _ (nz _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

