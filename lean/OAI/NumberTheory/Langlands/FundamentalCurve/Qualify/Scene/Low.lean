module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Field
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Print
public import OAI.NumberTheory.Langlands.Polarize.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Tick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Low cost and small distance to the peeled prefix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable [GermAPI] [SlopeTensor R] [TangentAPI]
variable {W : R.N} (s : Scene t C v) (Z : Gate L) (press : Press C W) (e : ProbeSeed D C)

open _root_.MeasureTheory Polarize

omit [TangentAPI] in
lemma peel_noise (f : Profile G) (r : ℝ)
    (eq : f.toFun = contour Z.1 v e r) (w : List Bool) {z} (hz : z ∈ field Z.1) :
    s.noise Z (tick D W f) (ext (printSeed press e.expr w)) z =
      Z.1.age * error (path Z.1 v e z w) (peel Z.1 v e r z) := by
  have run : depth Z z = fullRun Z.1 z := by
    rw [depth, delay, Box.profile_apply, ite_eq_left ⟨hz.1, hz.2.le⟩]
    rfl
  rw [noise, dist_comm, tick_here]
  change dist (v.value (depth Z z) z (printSeed press e.expr w)) _ / _ = _
  rw [run, eq, contour, indicator_of_mem hz, mul_assoc, ← fullRun]
  have mem := (peel_peak Z.1 v e s.one r z).mem
  rw [v.print_error _ _ s.one (run_pos _ _) _ _ mem, ← path, fullRun]
  rw [div_eq_iff (scale_pos _).ne']
  ring

lemma low (cost : List Bool → ℝ) (hn : ∀ w, 0 ≤ cost w)
    (he : ∀ w, cost (true :: w) + cost (false :: w) ≤ 2 * cost w)
    {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hB : cost [] < (b - a) * B) :
    ∃ r ∈ Ioo a b, ∀ f : Profile G, f.toFun = contour Z.1 v e r →
      ∀ ε > (0 : ℝ), ∃ w,
        cost w < B ∧ s.δ Z (tick D W f) (ext (printSeed press e.expr w)) < ε := by
  let μ := (kappa G).restrict (field Z.1)
  have : Fact (kappa G (field Z.1) < ⊤) := ⟨lt_top_iff_ne_top.mpr (field_small _)⟩
  obtain ⟨r, hr, good⟩ :=
    Polarize.price μ (path_law Z.1 v e s.one) (path_cont Z.1 v e) hn he ha hab hb hB
  refine ⟨r, hr, ?_⟩
  intro f eq ε hε
  have ha' := Z.1.pos
  have hm := s.mult
  obtain ⟨w, g, hc, hg, hi, small⟩ := good (ε/t.mult/Z.1.age) (by positivity)
  refine ⟨w, hc, ?_⟩
  rw [s.δ_field, ← lt_div_iff₀' hm]
  calc
    _ ≤ ∫ z, Z.1.age * g z ∂μ := by
      refine integral_mono_ae (s.integrable .. |>.restrict) (hi.const_mul _) ?_
      filter_upwards [ae_restrict_mem (field_open Z.1).measurableSet] with z hz
      exact (s.peel_noise Z press e f r eq w hz).trans_le
        (mul_le_mul_of_nonneg_left (hg z) ha'.le)
    _ < _ := by rwa [integral_const_mul, ← lt_div_iff₀' ha']

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
