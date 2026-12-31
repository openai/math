module

public import OAI.NumberTheory.Langlands.LMS.AtlasAPI
public import OAI.NumberTheory.Langlands.LMS.SceneBridge.ScenePack
public import OAI.NumberTheory.Langlands.Arrows.AtlasPrism
public import OAI.NumberTheory.Langlands.Arrows.Atlas.FlagDegree
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Arithmetic coordinates for a stage

In a nonzero frame. Convert between probability and total units.

* `asScore`: generic space identified with scores on generic subobjects
* `asRoom`: local space identified with the arithmetic room
* `flagDegree`: flag degree extending the arithmetic degree
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands Probability.Langlands

open Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
variable {v : Rows.View C D}

open _root_.MeasureTheory in
theorem SceneBridge.displacement_pack {S : LMS C} {T : Scene D}
    (b : S.SceneBridge v T) {X A} (j : v.Frame X A) (x y : S A) :
    displacement (b.pack j x) (b.pack j y) =
      ENNReal.ofReal A.dim • displacement x y := by
  have : IsFiniteMeasure (ENNReal.ofReal A.dim • displacement x y) :=
    ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top ..)⟩
  apply displacement_eq
  · exact (integrable_displacement ..).smul_measure (by simp)
  · intro s
    rw [callPayoff_smul_measure, callPayoff_displacement, ← b.pack_shift, b.gap_pack,
      ENNReal.toReal_ofReal A.dim_pos.le]

namespace Stage.AtlasBridge

variable {I : Type} {n : I → ℝ}
variable {U : Stage C n} {T : Atlas n D} (b : U.AtlasBridge v T)
variable [RecognitionAPI.{0}] (g : T.gen.Indicators)
variable {X : D} {A : Row C} (j : v.Frame X A)

/-- Generic coordinates. -/
def asScore : U.G A ≃o Score2 (Sb (g.gen X)) :=
  letI := b.gen.complete X
  (b.gen.pack j).trans (g.packEquiv X)

theorem asScore_apply (x : U.G A) :
    b.asScore g j x = g.pack (b.gen.pack j x) := rfl

@[simp] theorem asScore_zero : b.asScore g j 0 = 0 := by
  rw [asScore_apply, b.gen.pack_zero, g.pack_zero]

theorem asScore_shift (x : U.G A) (t : ℝ) :
    b.asScore g j (shift x t) = (b.asScore g j x).addConst t := by
  rw [asScore_apply, b.gen.pack_shift, g.pack_shift]; rfl

theorem asScore_dilate (x : U.G A) (t : ℝ) :
    b.asScore g j (dilate t x) = (b.asScore g j x).scale t := by
  rw [asScore_apply, b.gen.pack_dilate, g.pack_dilate]; rfl

theorem asScore_coneAdd (x y : U.G A) :
    b.asScore g j (coneAdd x y) = b.asScore g j x + b.asScore g j y := by
  rw [asScore_apply, b.gen.pack_coneAdd, g.pack_coneAdd]; rfl

theorem law_asScore (x : U.G A) :
    (b.asScore g j x).law = ENNReal.ofReal A.dim • displacement 0 x := by
  rw [asScore_apply, g.law_pack, ← b.gen.pack_zero j, b.gen.displacement_pack]

theorem mean_asScore (x : U.G A) :
    (b.asScore g j x).mean = A.dim * rk x := by
  rw [asScore_apply, g.mean_pack, b.gen.rk_pack]

theorem pair_asScore (x y : U.G A) :
    (b.asScore g j x).pair (b.asScore g j y) = A.dim * pairing x y := by
  rw [asScore_apply, asScore_apply, g.pair_pack, b.gen.pairing_pack]

theorem dist_asScore (x y : U.G A) :
    dist (b.asScore g j x) (b.asScore g j y) = √A.dim * dist x y := by
  rw [asScore_apply, asScore_apply, g.dist_pack, b.gen.dist_pack]

theorem continuous_asScore : Continuous (b.asScore g j) :=
  g.isometry_pack.continuous.comp (b.gen.continuous_pack j)

theorem continuous_asScore_symm : Continuous (b.asScore g j).symm := by
  apply LipschitzWith.continuous (K := ⟨(√A.dim)⁻¹, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change _ ≤ (√A.dim)⁻¹ * dist x y
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr A.dim_pos), ← b.dist_asScore g j,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

theorem inRange_asScore {x : U.G A} {a c : ℝ} :
    (b.asScore g j x).InRange a c ↔ shift 0 a ≤ x ∧ x ≤ shift 0 c := by
  rw [asScore_apply, g.inRange_pack, ← b.gen.pack_anchor j, ← b.gen.pack_anchor j]
  simp

/-- Degree in generic coordinates, total units. -/
def flagDegree : FlagDegree (Sb (g.gen X)) where
  toFun x := ↑A.dim * U.ht.d ((b.asScore g j).symm x)
  total := 0
  zero := by
    rw [← b.asScore_zero g j, OrderIso.symm_apply_apply, U.ht.d_zero, mul_zero]
  ne_top x := ne_of_lt ((mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.mpr A.dim_pos.le) (U.neutral.nonpos _)).trans_lt (by simp))
  usc := by
    have hc : Continuous (fun x : EReal => ↑A.dim * x) :=
      continuous_iff_continuousAt.mpr fun _ => EReal.Tendsto.const_mul
        Filter.tendsto_id (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
    exact hc.comp_upperSemicontinuous ((U.ht.usc A).comp (b.continuous_asScore_symm g j))
      (fun _ _ h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr A.dim_pos.le))
  supermod := by
    have hs : Supermodular (U.ht.d (A := A)) := by
      simpa using U.ht.ref_supermod (A := A) ∅ 0
    intro x y
    simp only [map_sup, map_inf]
    exact hs.real_mul A.dim_pos.le _ _
  addConst x t := by
    obtain ⟨x, rfl⟩ := (b.asScore g j).surjective x
    rw [← asScore_shift, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply,
      U.ht.d_shift, U.neutral.top_zero, mul_zero, EReal.coe_zero, add_zero, add_zero]
  scale x _ ht := by
    obtain ⟨x, rfl⟩ := (b.asScore g j).surjective x
    rw [← asScore_dilate, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply,
      U.ht.d_dilate x ht, mul_left_comm]

theorem flagDegree_asScore (x : U.G A) :
    b.flagDegree g j (b.asScore g j x) = ↑A.dim * U.ht.d x := by
  change ↑A.dim * U.ht.d ((b.asScore g j).symm _) = _
  rw [OrderIso.symm_apply_apply]

theorem flagDegree_pack (x : T.gen.P X) :
    b.flagDegree g j (g.pack x) = T.d X x := by
  obtain ⟨x, rfl⟩ := (b.gen.pack j).surjective x
  rw [← asScore_apply, flagDegree_asScore, b.d_pack]

variable [AtlasTheorem]

theorem degree_eq (w : ∀ i, (T.loc i).Windows) :
    (T.present g w).degree X = (b.flagDegree g j).degree :=
  T.degree_eq g w _ (b.flagDegree_pack g j)

variable {g} {w : ∀ i, (T.loc i).Windows}
variable {i : I} (Q : (T.present g w).Room (T.station g w) i X)

section
omit [RecognitionAPI.{0}]

/-- Local coordinates. -/
def asRoom : U.L i A ≃o Q :=
  letI := (b.loc i).complete X
  ((b.loc i).pack j).trans <|
    OrderIso.ofSurjective
      (OrderEmbedding.ofMapLEIff ((w i).readLocal Q)
        (fun _ _ => (w i).readLocal_le_readLocal Q))
      ((w i).surjective_readLocal Q)

theorem asRoom_apply (x : U.L i A) :
    b.asRoom j Q x = (w i).readLocal Q ((b.loc i).pack j x) := rfl

@[simp] theorem asRoom_zero : b.asRoom j Q 0 = 0 := by
  rw [asRoom_apply, SceneBridge.pack_zero, (w i).readLocal_zero]

theorem asRoom_shift (x : U.L i A) (t : ℝ) :
    b.asRoom j Q (shift x t) = shift (b.asRoom j Q x) t := by
  rw [asRoom_apply, SceneBridge.pack_shift, (w i).readLocal_shift]; rfl

theorem rk_asRoom (x : U.L i A) :
    rk (b.asRoom j Q x) = A.dim * rk x := by
  rw [asRoom_apply, (w i).rk_readLocal, SceneBridge.rk_pack]

theorem dist_asRoom (x y : U.L i A) :
    dist (b.asRoom j Q x) (b.asRoom j Q y) = √A.dim * dist x y := by
  rw [asRoom_apply, asRoom_apply, (w i).dist_readLocal, SceneBridge.dist_pack]

theorem displacement_asRoom (x y : U.L i A) :
    displacement (b.asRoom j Q x) (b.asRoom j Q y) =
      ENNReal.ofReal A.dim • displacement x y := by
  rw [← (b.loc i).displacement_pack j]
  apply displacement_eq _ _ (integrable_displacement ..)
  intro s
  rw [callPayoff_displacement, asRoom_apply, asRoom_apply,
    ← (w i).readLocal_shift, (w i).gap_readLocal]

end

variable [AtlasPrismTheorem]

theorem send_asScore (x : U.G A) :
    Q.prism.send (b.asScore g j x) = b.asRoom j Q (U.R i x) := by
  rw [asScore_apply, asRoom_apply, T.send_pack, b.pack_sun]

theorem j_asScore (x : U.G A) (y : U.L i A) :
    Q.prism.J (b.asScore g j x) (b.asRoom j Q y) = A.dim * (U.R i).J x y := by
  rw [asScore_apply, asRoom_apply, T.j_pack, b.j_pack]

end Stage.AtlasBridge
end OAI.NumberTheory.Langlands.LMS
