module

import Mathlib.Analysis.Calculus.MeanValue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone.Playbook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone.Stripe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Crawl

/-!
# Validity of oracle
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

namespace Dialtone
variable (R : Dialtone g) (H : House g V C)
open AlignCal

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology

private lemma psd_diag {ι : Type} [Fintype ι] {d : ι → ℝ} (p : ∀ i, 0 ≤ d i) :
    M.PSD (Oracle.diag M d) := by
  classical
  convert M.psd_gram (Oracle.diag M (fun i => √(d i))) using 1
  unfold Oracle.diag
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  congr 1
  funext i
  simp [smul_smul,Real.mul_self_sqrt (p i)]

variable {s : Shape}

lemma center_cont : Continuous (fun y => show M.Sq s.pos from center M (Ctx.mk s y)) := by
  classical
  refine continuous_matrix fun i j => ?_
  simp only [center_apply]
  by_cases e : i = j
  · simp only [ite_eq_left e]; fun_prop
  · simp only [ite_eq_right e]; fun_prop

private lemma center_incr {x : ℝ → s.pos → Noise} {d : s.pos → ℝ}
    (p : ∀ i, 0 < d i) (h : ∀ i, HasDerivAt (fun z => (x z i).val) (-d i) 0)
    {q : ℝ} (hq : q < 1) :
    ∀ᶠ z in 𝓝[>] (0:ℝ),
      M.PSD (center M ⟨s,x z⟩ - (center M ⟨s,x 0⟩ + z • q • Oracle.diag M d)) := by
  let gap z i := (3-(x z i).val) - ((3-(x 0 i).val) + z*(q*d i))
  have l : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ gap z i := by
    rw [eventually_all]; intro i
    have lim := (h i).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
    have lt : -d i < -(q*d i) := neg_lt_neg (mul_lt_of_lt_one_left (p i) hq)
    filter_upwards [lim.eventually (eventually_lt_nhds lt),self_mem_nhdsWithin]
      with z l (hz : 0 < z)
    rw [zero_add,smul_eq_mul,inv_mul_lt_iff₀ hz] at l
    unfold gap
    linarith
  filter_upwards [l] with z hz
  convert psd_diag (M := M) hz using 1
  classical
  unfold center Oracle.diag
  rw [← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_sub]
  congr 1; funext i
  dsimp only [gap,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  simp only [sub_smul,add_smul,mul_smul]

variable [SurfaceTheorem] {T : Script D s E}

lemma narrow_rank (h : D.Formula T) (x) :
    (len N).sb (R.narrow T x) = D.mass T (g.star ⟨s,x⟩).X :=
  Pack.rk_read _ (R.sees _) h

lemma narrow_cont (h : D.Formula T) :
    Continuous fun x => (len N).sb (R.narrow T x) := by
  simp_rw [R.narrow_rank h]
  have e : Continuous (fun x => show M.Sq s.pos from (g.star ⟨s,x⟩).X) := by
    simp_rw [g.X_star]
    exact center_cont
  exact (D.surface.lip h).continuousOn.comp_continuous e (fun _ => Book.legal _)

variable [PriceTheorem] [GrowthTheorem] {H} (b : H.Built)
include b

lemma dini (t : D.Formula T) {x : ℝ → s.pos → Noise} {d : s.pos → ℝ}
    (p : ∀ i, 0 < d i) (h : ∀ i, HasDerivAt (fun z => (x z i).val) (-d i) 0) :
    Dini (fun z => (len N).sb (R.narrow T (x z)))
      ((H.hall ⟨s,x 0⟩ E).glow (Oracle.diag M d) (wide H T (x 0))) := by
  intro c hc
  let P := H.hall ⟨s,x 0⟩ E
  let B := g.star ⟨s,x 0⟩
  let Y := Oracle.diag M d
  change M.eval (P.form (P.view B T)) Y < c at hc
  have e : ∀ᶠ q in 𝓝[<] (1:ℝ),
      M.eval (P.form (P.view B T)) (q • Y) < c := by
    simp only [map_smul, smul_eq_mul]
    have t : Tendsto (fun q => q) (𝓝[<] (1:ℝ)) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine (t.mul_const _).eventually (eventually_lt_nhds ?_)
    rwa [one_mul]
  obtain ⟨q,cq,q1,q0⟩ := (e.and ((show ∀ᶠ q in 𝓝[<] (1:ℝ), q < 1 from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds zero_lt_one)))).exists
  have py : M.PSD (q • Y) := (psd_diag (fun i => (p i).le)).smul q0.le
  have l : -c < -P.glow (q • Y) (P.view B T) := neg_lt_neg cq
  simp_rw [R.narrow_rank t]
  filter_upwards [Parlor.crawl0 b.resident t py l, center_incr (M := M) p h q1,
    self_mem_nhdsWithin] with z l hz (zp : 0 < z)
  have le : D.mass T (g.star ⟨s,x z⟩).X ≤ D.mass T (B.swing (z • q • Y)) := by
    refine D.surface.anti t (B.swing_legal (py.smul zp.le)) (Book.legal _) ?_
    rw [g.X_star,g.swing_star]
    exact hz
  rw [div_le_iff₀ zp]
  linarith

lemma valid [TensorMeasured C]
    (formula : ∃ c : ℝ, 0 < c ∧ ∀ x y,
      rk (R.pair x y) = c * Matching.det x y ^ M.a) :
    (R.oracle H).Valid where
  toPlaybook := R.playbook b
  rank := by
    rintro s E _ _ ⟨T,h,rfl,rfl⟩ x
    exact (R.narrow_rank h x).trans ((H.hall _ _).rk_view _ h).symm
  continuous := by
    rintro s E _ _ ⟨T,h,rfl,rfl⟩
    exact R.narrow_cont h
  regular := by
    rintro s E _ _ ⟨T,h,rfl,rfl⟩ x
    exact (H.hall _ _).clear b.resident _ h
  dini := by
    rintro s E _ _ ⟨T,h,rfl,rfl⟩ x d
    exact R.dini b h
  len_slot := R.len_slot
  len_pair := formula
  approx := R.approx

end Dialtone
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
