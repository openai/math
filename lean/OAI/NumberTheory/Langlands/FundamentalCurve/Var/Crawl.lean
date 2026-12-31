module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Walk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.MarketLip

/-!
# Lower loss bound
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
variable [SurfaceTheorem] [PriceTheorem]

lemma Voice.Audible.taxes_ray (v : V.Audible) (hx : D.Legal m X) (ht : D.Formula T)
    {Z} (pz : M.PSD Z) (F : M.Rect m.A.pos κ) (r : ℝ) :
    Tendsto (fun z : ℝ => V.taxes (X+z • Z) F r r T) (𝓝[>] 0)
      (𝓝 (V.taxes X F r r T)) := by
  let f (z : ℝ) := X+z • Z
  let s := f '' Set.Icc 0 1
  have cf : Continuous f := by unfold f; fun_prop
  have hs : IsCompact s := isCompact_Icc.image cf
  have fx : f 0 = X := by simp [f]
  have xs : X ∈ s := ⟨0,by norm_num,fx⟩
  have good : ∀ y ∈ s, D.Legal m y := by
    rintro _ ⟨z,hz,rfl⟩
    exact hx.move pz hz.1
  have tf : Tendsto f (𝓝[>] 0) (𝓝[s] X) := by
    rw [← fx]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_nhdsWithin_of_tendsto_nhds cf.continuousAt.tendsto)
      (Eventually.mono (Icc_mem_nhdsGT zero_lt_one : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Set.Icc _ _)
        (fun z hz => ⟨z,hz,rfl⟩))
  suffices ContinuousOn (fun Y => V.taxes Y F r r T) s from (this X xs).tendsto.comp tf
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine (continuousOn_const.mul ((D.surface.lip ht).continuousOn.mono
    (fun y hy => good y hy))).sub ?_
  exact (v.price_cont _ (uses_levy ht r r) hs good).comp
    (show ContinuousOn (fun Y => (Y,M.point F i,r)) s by fun_prop) (fun _ h => h)

namespace Parlor
variable [MetricSpace L] [RankMetric L] [GrowthTheorem]
variable (v : V.Resident)
include v

variable {B : Book g ι m} {Y Z : M.Sq ι}

lemma crawl (ht : D.Formula T) (py : M.PSD Y) (pz : M.PSD Z)
    (low : w < -P.glow Y (P.view B T)) :
    ∀ᶠ z in 𝓝[>] (0:ℝ),
      z*w < D.mass T (B.swing (z • Z)) - D.mass T (B.swing (z • (Z+Y))) := by
  obtain ⟨x,rfl⟩ := py.gram
  obtain ⟨r,pr,h⟩ := ((P.clear v B ht).quote_glow v x).tight w low
  rw [← charge_eq B ht] at h
  have e : Tendsto (fun z => 1+(Fintype.card ι)*(z*r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (show ContinuousAt (fun z => 1+(Fintype.card ι)*(z*r)) 0 by fun_prop).tendsto
  have f := (v.toRegulated.toAudible.taxes_ray B.legal ht (pz.sandwich B.aim) (B.aim*x) r).div
    e one_ne_zero
  rw [div_one] at f
  filter_upwards [self_mem_nhdsWithin,f.eventually (eventually_gt_nhds h)] with z (hz : 0 < z) h
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left h hz) (le_sub_comm.mpr ?_)
  rw [Pi.div_apply,← mul_div_assoc,B.swing_smul,B.swing_smul,map_add,smul_add, ← add_assoc]
  simpa only [ModeShift, ModeAlg.sandwich_apply,conjTranspose_mul,Matrix.mul_assoc] using
    v.secant B.stack (B.legal.move (pz.sandwich _) hz.le) ht (B.aim*x) hz pr

lemma crawl0 (ht : D.Formula T) (py : M.PSD Y)
    (low : w < -P.glow Y (P.view B T)) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), z*w ≤ D.mass T B.X - D.mass T (B.swing (z • Y)) := by
  filter_upwards [crawl v ht py M.psd_zero low] with z h
  simpa using h.le

lemma walk_part (ht : D.Formula T) (py : M.PSD Y)
    (d : M.PSD (Z-Y)) (h : B.Walk T Z w)
    (cost : w + P.glow (Z-Y) (P.view B T) < u) : B.Walk T Y u := by
  rw [Book.walk_iff]
  filter_upwards [Book.walk_iff.mp h,
    crawl v ht d py (w := w-u) (by linarith)] with z h e
  rw [add_sub_cancel] at e
  linarith

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
