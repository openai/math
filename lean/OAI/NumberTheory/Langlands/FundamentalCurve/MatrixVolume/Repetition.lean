module

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.RepeatAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Normalization
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Calculus
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Compression

/-! Exact repeated volumes. -/


noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


variable [Fintype ι]

private def cost (D : Sq n ι) (x : ι → Mat n) : Sq n Unit :=
  (col x)ᴴ * inverse D * col x

private lemma cost_herm (hd : Herm A D) (hp : Pos D) (hx : Column A x) :
    Herm A (cost D x) := by
  simpa [cost] using (hp.herm_inverse hd).sandwich hx.col.conjTranspose

private lemma cost_trace (D : Sq n ι) (x) :
    width a (cost D x) () = a * tr (sqr x * inverse D) := by
  rw [sqr_eq, Matrix.mul_assoc, tr_comm]
  simp [tr,width,cost,trace]

private lemma cost_psd (hp : Pos D) (x) (r : ℕ) :
    PSD (attach (repeated r D) (col (x ∘ Prod.fst)) (cost D x)) := by
  have h : PSD (attach D (col x) (cost D x)) := by
    rw [psd_attach_swap, psd_attach hp]
    simp [cost,schur,PSD.zero]
  convert h.submatrix (Sum.map (Prod.fst (β := Fin r)) id) using 1
  ext (i|i) (j|j) : 1 <;> rfl

namespace Laws

private def ratio (a : ℝ) (V : Volume n) (r : ℕ) (D : Sq n ι) :=
  V.v (repeated r D) / factor a D

variable (L : Laws A a V)
include L

private def extra (V : Volume n) (r : ℕ) (D : Sq n ι) (x : ι → Mat n) :=
  V.v (attach (repeated r D) (col (x ∘ Prod.fst)) (cost D x))

private lemma ratio_deriv (r : ℕ) (hd : Herm A D) (hx : Column A x) (t : ℝ)
    (hp : Pos (D - t • sqr x)) :
    HasDerivWithinAt (fun s => ratio a V r (D - s • sqr x))
      (extra V r (D - t • sqr x) x / factor a (D - t • sqr x)) (Ici t) t := by
  let E := D - t • sqr x
  have he : Herm A E := hd.sub (hx.sqr.smul t)
  have hy : Column A (x ∘ Prod.fst (β := Fin r)) := fun i => hx _
  have hv : HasDerivWithinAt (fun s => V.v (repeated r (D - s • sqr x)))
      (-V.R a (repeated r E) (x ∘ Prod.fst)) (Ici t) t :=
    L.deriv_backward (hd.repeated r) hy t
  have hd' : HasDerivAt (fun s : ℝ => D - s • sqr x) ((-1:ℝ) • sqr x) t := by
    simpa using ((hasDerivAt_id' t).smul_const (sqr x)).const_sub D
  have hn := (hp.factor_pos a).ne'
  convert! hv.div (hasDerivAt_factor hp hd' a).hasDerivWithinAt hn using 1
  rw [extra,L.positive_probe (he.repeated r) hy (cost_herm he hp hx) (cost_psd hp x r),
    cost_trace, Matrix.smul_mul, tr_smul]
  dsimp only [E]
  field_simp
  ring

private lemma ratio_square (r : ℕ) (hd : Herm A D) (hp : Pos D) (hx : Column A x) :
    ratio a V r (D + sqr x) ≤ ratio a V r D := by
  let E := D + sqr x
  let F := fun t : ℝ => E - t • sqr x
  have he : Herm A E := hd.add hx.sqr
  have hf t : Herm A (F t) := he.sub (hx.sqr.smul t)
  have pc (t) (ht : t ≤ 1) : Pos (F t) := by
    rw [show F t = D + (1-t) • sqr x by rw [sub_smul,one_smul]; unfold F E; abel]
    exact hp.add ((psd_sqr x).smul (sub_nonneg.mpr ht))
  have hc : Continuous F := by unfold F; fun_prop
  have hc' : ContinuousOn (fun t => ratio a V r (F t)) (Icc (0:ℝ) 1) := by
    refine ContinuousOn.div (L.continuous_v (hc.matrix_submatrix _ _)
      (fun t => (hf t).repeated r)).continuousOn ?_
      (fun t ht => ((pc t ht.2).factor_pos a).ne')
    exact fun t ht => (((contDiffAt_factor (k := 0) (pc t ht.2) a).continuousAt).comp
      hc.continuousAt).continuousWithinAt
  suffices ratio a V r E ≤ ratio a V r (F 1) by simpa [F,E]
  refine image_le_of_deriv_right_le_deriv_boundary continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ (ratio a V r E)) (by simp [F]) hc'
    (fun t ht => L.ratio_deriv r he hx t (pc t ht.2.le)) ?_ (right_mem_Icc.mpr zero_le_one)
  intro t ht
  have pf := pc t ht.2.le
  exact div_nonneg (L.range (((hf t).repeated r).attach
    (fun _ _ => hx _) (cost_herm (hf t) pf hx))).1 (pf.factor_pos a).le

private lemma ratio_anti (r : ℕ) (hd : Herm A D) (hp : Pos D)
    (he : Herm A E) (hle : PSD (E-D)) : ratio a V r E ≤ ratio a V r D := by
  rw [show E = D + (E-D) by abel]
  refine psd_induction (fun X => ∀ {D}, Herm A D → Pos D →
    ratio a V r (D+X) ≤ ratio a V r D)
    (by simp) ?_ ?_ (he.sub hd) hle hd hp
  · intro X Y hx _ px _ ix iy D hd hp
    rw [← add_assoc]
    exact (iy (hd.add hx) (hp.add px)).trans (ix hd hp)
  · exact fun _ hx _ hd hp => L.ratio_square r hd hp hx

variable {r : ℕ} (ha : a = r)
include ha

private lemma scalar [DecidableEq ι] {s : ℝ} (hs : 0 < s) :
    ratio a V r (s • (1 : Sq n ι)) = (r.factorial : ℝ) ^ Fintype.card ι := by
  have hd : determinant (s • (1 : Sq n ι)) = s ^ (Fintype.card ι * n) := by
    rw [determinant_eq,flat_smul,flat_one, ← Complex.coe_smul,det_smul,det_one,mul_one,
      ← Complex.ofReal_pow,Complex.ofReal_re,Fintype.card_prod,Fintype.card_fin]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast L.n_pos.ne'
  have hf : factor a (s • (1 : Sq n ι)) = s ^ (Fintype.card ι * r) := by
    rw [factor,hd,← Real.rpow_natCast_mul hs.le,← Real.rpow_natCast,ha]
    congr 1
    push_cast
    field_simp
  rw [ratio,hf,show repeated r (s • (1 : Sq n ι)) = s • repeated r 1 from rfl,
    L.homogeneous (Herm.one.repeated _) hs,L.normalization ha,Fintype.card_prod,Fintype.card_fin]
  field_simp

private lemma ratio_const (hd : Herm A D) (hp : Pos D) :
    ratio a V r D = (r.factorial : ℝ) ^ Fintype.card ι := by
  classical
  apply le_antisymm
  · have hc : Continuous (fun s : ℝ => D - s • 1) := by fun_prop
    obtain ⟨s,hs,he⟩ := (eventually_mem_nhdsWithin.and
      ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (pos_near (by simpa)))).exists
    rw [← L.scalar ha hs]
    exact L.ratio_anti r (Herm.one.smul s) (Pos.one.smul hs) hd
      (he (hd.sub (Herm.one.smul s)).1).psd
  · obtain ⟨s,hs,he⟩ := exists_pos_shift hd.1.neg
    rw [← L.scalar ha hs]
    exact L.ratio_anti r hd hp (Herm.one.smul s) (by rw [sub_eq_add_neg,add_comm]; exact he.psd)

private lemma extra_zero (hd : Herm A D) (hp : Pos D) (hx : Column A x) :
    extra V r D x = 0 := by
  have hc : Continuous (fun s : ℝ => D - s • sqr x) := by fun_prop
  have hz : HasDerivAt (fun s : ℝ => ratio a V r (D - s • sqr x)) 0 0 := by
    refine (hasDerivAt_const _ ((r.factorial : ℝ)^Fintype.card ι)).congr_of_eventuallyEq ?_
    filter_upwards [(hc.continuousAt (x := 0)).eventually (pos_near (by simpa))] with s hs
    have he := hd.sub (hx.sqr.smul s)
    exact L.ratio_const ha he (hs he.1)
  have hv := L.ratio_deriv r hd hx 0 (by simpa)
  rw [zero_smul,sub_zero] at hv
  have h := (hv.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hz.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
  exact (div_eq_zero_iff.mp h).resolve_right (hp.factor_pos a).ne'

public theorem repetition : Repetition A a V r where
  volume hd hp := (div_eq_iff (hp.factor_pos a).ne').mp (L.ratio_const ha hd hp)
  probe {ι} _ {D} hd hp {x} hx t := by
    have hd' := hd.repeated r
    have hy : Column A (x ∘ Prod.fst (β := Fin r)) := fun _ => hx _
    have hq := cost_herm hd hp hx
    have ps := cost_psd hp x r
    refine L.exact_probe hd' hy hq ps ?_ t
    exact (sub_eq_zero.mp ((L.positive_probe hd' hy hq ps).symm.trans
      (L.extra_zero ha hd hp hx))).symm

end Laws

public theorem repetitionTheorem : RepetitionTheorem :=
  ⟨fun L ha => L.repetition ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
