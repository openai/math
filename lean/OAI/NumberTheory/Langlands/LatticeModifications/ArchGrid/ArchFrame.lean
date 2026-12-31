module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stage
import OAI.NumberTheory.Langlands.Tiling

/-!
# Coordinate bounds for offset comparisons

Within a small cube the frame change is controlled by displacement,
and its pulse entries give the physical coordinate difference up to
relative error O(side length). Absolute differences suffice, if the
cube is small enough for the desired precision.
-/

open Real Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

/-- Entrywise and norm bounds used for frame comparisons in physical rows. -/
public structure Dial {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (m : Micro) (δ : ℝ) (dst src : Fin d → ι) (s : ℝ) (z : Fin d → ℝ) (A : GL ι ℝ) : Prop where
  small : ‖A.val - 1‖ ≤ δ
  bound : ‖A.val - 1‖ ≤ m.lg * ‖z‖ / s
  entry (j) : |s * (A.val - 1) (dst j) (src j) - z j| ≤ δ * ‖z‖

/-- High precision. -/
public abbrev Snug {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (m : Micro) (dst src : Fin d → ι) (s : ℝ) (z : Fin d → ℝ) (A : GL ι ℝ) :=
  Dial m (exp (-(m.lg^4))) dst src s z A

variable {I : Type*} {U : UFrame I} {m : I → Micro} {ℓ δ : I → ℝ}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

public theorem dial (hs : S.OkLie) (q : Gears) (x : Chip) (style : CubeStyle)
    (hm : BigMicro U m) (hl : Tendsto ℓ U.f (𝓝[>] 0))
    (hd : ∀ C : ℝ, 0 < C → ∀ᶠ i in U.f, C * ℓ i ≤ δ i) :
    ∀ᶠ i in U.f, ∀ g ∈ (S.chartAt style).cube (ℓ i), ∀ h ∈ (S.chartAt style).cube (ℓ i),
      ‖(S.offsetW (h⁻¹*g)).val - 1‖ ≤ (m i).lg * ℓ i ∧
      Dial (m i) (δ i) S.chassis.dst S.chassis.src (scale q x (m i))
        (coord q x (m i) S.chart g - coord q x (m i) S.chart h)
        (S.offsetW (h⁻¹*g)) := by
  have cube := hs.coupled style
  obtain ⟨L,hL,y⟩ := cube.lip
  have c := hs.chart_ok.toLocal
  obtain ⟨B,hB,e⟩ := hs.bound
  obtain ⟨C,hC,r⟩ := c.rel
  have b : ∀ᶠ z : Offset S.n F × Offset S.n F in 𝓝 (1,1),
      ‖(S.offsetW (z.1⁻¹*z.2)).val - 1‖ ≤ 2 * B * ‖S.chart.coord z.2 - S.chart.coord z.1‖ := by
    have t : Tendsto (fun z : Offset S.n F × Offset S.n F => z.1⁻¹*z.2) (𝓝 (1,1)) (𝓝 1) := by
      simpa using (show Continuous (fun z : Offset S.n F × Offset S.n F => z.1⁻¹*z.2) by fun_prop).tendsto
        ((1 : Offset S.n F),(1 : Offset S.n F))
    filter_upwards [t.eventually e, c.displacement 2 (by norm_num)] with z hz d
    refine hz.trans ?_
    rw [mul_comm 2 B,mul_assoc,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left d.1 hB.le
  have t := hl.mono_right nhdsWithin_le_nhds
  filter_upwards [hl.eventually self_mem_nhdsWithin,
    (t.prodMk_nhds t).eventually (cube.exterior.near_prod_cube (b.and r)),
    t.eventually (cube.exterior.near_cube y), t.eventually cube.exterior.bound,
    hd (2*B*L) (by positivity), hd (C*L) (by positivity),
    hm.lg.eventually (eventually_ge_atTop (2*B)),
    hm.lg.eventually (eventually_ge_atTop (2*B*L))] with
    i pos pair lip rad sm se one big g hg h hh
  obtain ⟨bg,re⟩ := pair h hh g hg
  have w a ha : ‖S.chart.coord a‖ ≤ L * ℓ i / 2 :=
    (lip a ha).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (rad a ha) hL.le)
  have bd : ‖(S.offsetW (h⁻¹*g)).val - 1‖ ≤ 2*B*L*ℓ i := by
    refine bg.trans ?_
    rw [mul_assoc (2*B)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le ..).trans (by linarith [w g hg,w h hh])
  have pos : 0 < ℓ i := pos
  have sp := scale_pos q x (m i)
  unfold coord
  rw [← smul_sub]
  refine ⟨bd.trans (mul_le_mul_of_nonneg_right big pos.le), bd.trans sm,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs,abs_of_pos sp,
      mul_comm (scale ..), ← mul_assoc, mul_div_cancel_right₀ _ sp.ne']
    exact bg.trans (by gcongr)
  · intro j
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos sp, Pi.smul_apply,smul_eq_mul,
      ← mul_sub,abs_mul,abs_of_pos sp,mul_left_comm (δ i) (scale ..)]
    apply mul_le_mul_of_nonneg_left _ sp.le
    refine (norm_le_pi_norm
      (S.chart.coord (h⁻¹*g) - (S.chart.coord g - S.chart.coord h)) j).trans ?_
    refine re.trans ?_
    gcongr
    apply le_trans _ se
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith [w h hh,mul_pos hL pos]

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
