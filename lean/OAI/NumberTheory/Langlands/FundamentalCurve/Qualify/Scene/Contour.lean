module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Sketch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Peeling the limiting prefix at each price parameter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {L : ℝ} (I : Box L)

section
variable {G : Type}


def fullRun (I : Box L) (z : TimeGroup G) := I.age * scale z

lemma run_pos (z : TimeGroup G) : 0 < fullRun I z :=
  mul_pos I.pos (scale_pos _)

def field (I : Box L) : Set (TimeGroup G) := {z | z.1.toAdd ∈ I.band.interior}

variable [TopologicalSpace G]

lemma field_open : IsOpen (field I (G := G)) :=
  isOpen_Ioo.preimage (show Continuous (fun z : TimeGroup G => z.1.toAdd) by fun_prop)

end

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}

variable {C : R.N} (v : Sight P D)
variable (e : ProbeSeed D C)
open Polarize

-- parameter order I v e
def path (z : TimeGroup G) := v.curves (fullRun I z) z e.expr

def peel (r : ℝ) (z : TimeGroup G) := last (path I v e z []) r

def contour (r : ℝ) : TimeGroup G → ℝ :=
  (field I).indicator fun z => (1 - peel I v e r z) * I.age

variable [GermSpecAPI]

lemma path_cont [TangentAPI] (x : ℝ) (hx : x ∈ Icc 0 1) :
    Continuous (fun z => path I v e z [] x) :=
  v.curve_cont e (continuous_const.mul continuous_scale) (run_pos I) hx

variable [SlopeTensor R] (hc : (R.ofN C).rank = 1)
include hc

lemma path_law (z) : IsCurve (path I v e z) :=
  v.curve_law _ hc (run_pos _ _) _

lemma peel_peak (r z) : Peak (path I v e z []) r (peel I v e r z) :=
  ((path_law I v e hc z).slopes []).peak r

lemma contour_sketch [TangentAPI] (r) : Sketch I (contour I v e r) := by
  have usc : UpperSemicontinuous (peel I v e r) :=
    last_usc (fun z => (path_law I v e hc z).slopes []) (path_cont I v e) r
  have nn (z) : 0 ≤ contour I v e r z :=
    indicator_nonneg (fun z _ => mul_nonneg
      (sub_nonneg.mpr (peel_peak I v e hc r z).mem.2) I.pos.le) _
  refine ⟨lowerSemicontinuous_iff_isOpen_preimage.mpr ?_, nn, ?_⟩
  · intro t
    rcases lt_or_ge t 0 with ht | ht
    · rw [show contour I v e r ⁻¹' Ioi t = univ from
        eq_univ_of_forall (fun z => ht.trans_le (nn z))]
      exact isOpen_univ
    · have eq : contour I v e r ⁻¹' Ioi t =
          field I ∩ peel I v e r ⁻¹' Iio (1 - t/I.age) := by
        ext z
        simp only [mem_preimage, mem_Ioi, contour, mem_inter_iff, mem_Iio]
        by_cases hz : z ∈ field I
        · rw [indicator_of_mem hz, and_iff_right hz, ← div_lt_iff₀ I.pos]
          constructor <;> intro <;> linarith
        · rw [indicator_of_notMem hz]
          simp [hz, ht]
      rw [eq]
      exact (field_open I).inter (upperSemicontinuous_iff_isOpen_preimage.mp usc _)
  · intro z
    rw [contour]
    by_cases hz : z ∈ field I
    · rw [indicator_of_mem hz, Box.profile_apply, ite_eq_left ⟨hz.1, hz.2.le⟩]
      exact mul_le_of_le_one_left I.pos.le (sub_le_self _ (peel_peak I v e hc r z).mem.1)
    · rw [indicator_of_notMem hz]
      exact I.profile.nonneg_apply z

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
