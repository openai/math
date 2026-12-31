module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.ChimeOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot.ShotZip
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSTaylor
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSHeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Size.Slack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Gap

/-!
# Small-coefficient exponential moment bounds, stable under tensoring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {N P : ℕ}
variable {rep : ι → Fin N → Fin N}

namespace Chime
open Link BS
variable (x y : Chime R rel N)
open Real

structure Mild (P : ℕ) (rep : ι → Fin N → Fin N)
    (F : BS (A ⊗ᵣ x.a)) : Prop where
  hi i j :
    (x.root.view (x.cell.x i)).heat ((x.tip j).view (x.cell.x i)) (1-slack P)⁻¹ ≤
      exp ((1/2 + 10 * slack P) * x.time)
  lo i j :
    ((x.tip (rep i j)).view (x.cell.x i)).heat
      ((x.tip j).view (x.cell.x i)) (slack P)⁻¹ ≤ exp x.time
  pair j : (x.root.see F).heat ((x.tip j).see F) 2 ≤ exp (4 * x.time)

omit [NeutralTensor R] in
private lemma nn (F G : BS A) (r : ℝ) : 0 ≤ F.heat G r :=
  MeasureTheory.integral_nonneg (fun _ => (exp_pos _).le)

variable {x y} {F : BS (A ⊗ᵣ x.a)} {G : BS (B ⊗ᵣ y.a)}

lemma Mild.zip (g : x.Good P rep)
    (a : x.Mild P rep F) (b : y.Mild P rep G) :
    (x.zip y).Mild P rep (F.zip G) where
  hi i j := by
    rw [g.time_zip, zip_root, zip_tip, zip_x, Shot.view_zip, Shot.view_zip,
      BS.zip, BS.zip, heat_mv, heat_tensor, mul_add, exp_add]
    exact mul_le_mul (a.hi i j) (b.hi i j) (nn ..) (exp_pos _).le
  lo i j := by
    rw [g.time_zip, zip_tip, zip_tip, zip_x, Shot.view_zip, Shot.view_zip,
      BS.zip, BS.zip, heat_mv, heat_tensor, exp_add]
    exact mul_le_mul (a.lo i j) (b.lo i j) (nn ..) (exp_pos _).le
  pair j := by
    rw [g.time_zip, zip_root, zip_tip, Shot.see_zip, Shot.see_zip, heat_mv,
      BS.zip, BS.zip, heat_mv, heat_tensor, mul_add, exp_add]
    exact mul_le_mul (a.pair j) (b.pair j) (nn ..) (exp_pos _).le

variable [Fintype ι] [Nonempty ι]
open Filter _root_.Topology

private lemma ev_mild (api : AdmitEstimates p) (s : Size P rep)
    (g : x.Good P rep) (a : Admit p x.cell F) (t : x.time = 1) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0 ≤ r → (x.scale r).Mild P rep (F.scale r) := by
  have hi := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    heat_coeff (by simp [Shot.view_mean, g.mean])
      (s.coeff_hi (d_nonneg ..) (g.view_gap s t i j))
  have lo := eventually_all.mpr fun i => eventually_all.mpr fun j => by
    have h := g.cover i j
    rw [t, mul_one] at h
    exact heat_coeff (by simp [Shot.view_mean]) (s.coeff_lo h)
  have sl j : 2 ^ 2 * (x.root.see F).d ((x.tip j).see F)^2 / 2 < 4 := by
    have := s.gap_upper (d_nonneg ..) (g.see_gap s api t a j).2
    linarith
  have ev := eventually_all.mpr fun j => heat_coeff (by simp [Shot.see_mean, g.mean]) (sl j)
  filter_upwards [hi, lo, ev] with r h k m
  intro hr
  constructor
  · intro i j
    rw [time_scale x hr, t, mul_one, scale_root, scale_tip, scale_x,
      ← Shot.scale_view, ← Shot.scale_view]
    exact h i j hr
  · intro i j
    rw [time_scale x hr, t, mul_one, scale_tip, scale_tip, scale_x,
      ← Shot.scale_view, ← Shot.scale_view]
    simpa only [one_mul] using k i j hr
  · intro j
    rw [time_scale x hr, t, mul_one, scale_root, scale_tip,
      ← Shot.scale_see, ← Shot.scale_see]
    exact m j hr

lemma mild (api : AdmitEstimates p) (s : Size P rep)
    (g : x.Good P rep) (a : Admit p x.cell F) (t : x.time = 1) :
    ∃ η > (0:ℝ), ∀ r ∈ Set.Icc 0 η, (x.scale r).Mild P rep (F.scale r) := by
  obtain ⟨ε, z, h⟩ := Metric.eventually_nhds_iff_ball.mp (ev_mild api s g a t)
  refine ⟨ε/2, by positivity, fun r hr => h r ?_ hr.1⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
  linarith [hr.2]

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
