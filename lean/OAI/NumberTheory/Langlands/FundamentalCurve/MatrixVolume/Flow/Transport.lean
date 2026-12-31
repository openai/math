module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Flow
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Calculus
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Laws.Dyadic
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Slope
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Mean

/-! Full transport along the diagonal clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Flow
open Discrete
variable {S : Type} (F : Flow A a V ι κ S)

def cols (H : Sq n (ι ⊕ κ)) := H.submatrix id Sum.inr
def tail (H : Sq n (ι ⊕ κ)) := H.submatrix Sum.inr Sum.inr

def vel [Fintype κ] (H : Sq n (ι ⊕ κ)) := cols H * (cols H)ᴴ

private def sq (H : space A (ι ⊕ κ)) (j : κ) :=
  ((herm H).column (.inr j)).sqr.vec

variable [Fintype κ]

private lemma vel_eq (H : space A (ι ⊕ κ)) :
    vel H.val = (∑ j, sq H j).val := by
  ext i k : 1
  simp [vel,cols,mul_apply,sq,sqr,Matrix.sum_apply,column]

private lemma tr_tail (H : Sq n (ι ⊕ κ)) :
    a * tr (tail H) = ∑ j, width a H (.inr j) := by
  simp [tr,Matrix.trace,tail,width,theta,Matrix.sum_apply,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]

variable [Fintype ι] {H : space A (ι ⊕ κ)} {t : ℝ} {d : space A (ι ⊕ κ) × ℝ →L[ℝ] ℝ}

private lemma loss_lim (ht : t ∈ Icc (0:ℝ) 1)
    (hd : HasFDerivAt F.f d (H,t)) {p} (hp : Approx (F.u : Filter S) F.N p t) (j : κ) :
    Tendsto (fun s =>
        V.loss a (((F.row s).run (F.N s) (p s)).mat a H.val)
          (F.laws.probe (F.row s) (F.N s) (p s) H.val j)
          (width a H.val (.inr j) + F.N s j))
      F.u (𝓝 (d (sq H j,0))) := by
  let v := sq H j
  have hf : Tendsto (fun r : ℝ => (F.f (H + r • v,t) - F.f (H,t))/r)
      (𝓝[>] 0) (𝓝 (d (v,0))) := by
    simpa [Prod.smul_mk] using slope_forward hd (v,0)
  have hb : Tendsto (fun r : ℝ => (F.f (H,t) - F.f (H - r • v,t))/r)
      (𝓝[>] 0) (𝓝 (d (v,0))) := by
    simpa [Prod.smul_mk] using slope_backward hd (v,0)
  have hg := (hb.const_mul (1+2*a)).sub (hf.const_mul (2*a))
  rw [show (1+2*a)*d (v,0) - 2*a*d (v,0) = d (v,0) by ring] at hg
  have hl (K) : Tendsto (fun s => F.step s K (p s)) F.u (𝓝 (F.f (K,t))) :=
    F.evolution.tendsto ht hp tendsto_const_nhds
  have hn : Tendsto (fun s => width a H.val (.inr j) + F.N s j) F.u atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp (F.big j))
  rw [tendsto_order]
  constructor
  · intro b h
    obtain ⟨r,hr,hb'⟩ := (eventually_mem_nhdsWithin.and (hg.eventually (lt_mem_nhds h))).exists
    have hm := (((hl H).sub (hl (H-r • v))).div_const r |>.const_mul (1+2*a)).sub
      (((hl (H+r • v)).sub (hl H)).div_const r |>.const_mul (2*a))
    filter_upwards [hm.eventually (lt_mem_nhds hb'), F.ok,
      hn.eventually (eventually_ge_atTop (2*a/r))] with s hs he ht
    apply hs.trans_le
    have h₁ := F.laws.loss_backward ((he.run (F.N s) (p s)).herm (herm H) a)
      (F.laws.column_probe he (F.N s) (p s) (herm H) j) hr ht
    rw [sub_eq_add_neg _ (r • _), ← neg_smul, F.laws.probe_step, F.laws.probe_step,
      neg_smul, ← sub_eq_add_neg] at h₁
    exact h₁
  · intro b h
    obtain ⟨r,hr,hb'⟩ := (eventually_mem_nhdsWithin.and (hf.eventually (gt_mem_nhds h))).exists
    have hm := ((hl (H+r • v)).sub (hl H)).div_const r
    filter_upwards [hm.eventually (gt_mem_nhds hb'), F.ok, hn.eventually (eventually_gt_atTop 0)]
      with s hs he ht
    have h₁ := F.laws.loss_forward ((he.run (F.N s) (p s)).herm (herm H) a)
      (F.laws.column_probe he (F.N s) (p s) (herm H) j) ht hr
    rw [F.laws.probe_step] at h₁
    exact h₁.trans_lt hs

private lemma pde (ht : t ∈ Ioo (0:ℝ) 1) (hd : HasFDerivAt F.f d (H,t)) :
    d (∑ j, sq H j, 1) = a * tr (tail H.val) * F.f (H,t) := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have h : d (0,1) = ∑ j, (width a H.val (.inr j) * F.f (H,t) - d (sq H j,0)) := by
    refine F.evolution.time_derivative ⟨ht.1.le,ht.2⟩ hd _ ?_
    intro p hp j
    refine (((F.evolution.tendsto ht' hp tendsto_const_nhds).const_mul _).sub
      (F.loss_lim ht' hd hp j)).congr' ?_
    filter_upwards [F.ok,F.evolution.eventually_pos] with s hs he
    exact (F.laws.difference_run hs (herm H) _ _ (he j)).symm
  rw [show ((∑ j, sq H j),(1:ℝ)) = (∑ j, (sq H j,(0:ℝ))) + (0,1) by
      apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum],
    map_add,map_sum,h,tr_tail,Finset.sum_sub_distrib,Finset.sum_mul]
  ring

lemma transport (ht : t ∈ Ioo (0:ℝ) 1) {X : ℝ → space A (ι ⊕ κ)}
    (hX : HasDerivAt (fun s => (X s).val) (vel (X t).val) t) :
    HasDerivAt (fun s => F.f (X s,s)) (a * tr (tail (X t).val) * F.f (X t,t)) t := by
  let v := fun H : space A (ι ⊕ κ) => ∑ j, sq H j
  have cv : Continuous v := by
    apply continuous_induced_rng.mpr
    have hm : Continuous (fun H : space A (ι ⊕ κ) => vel H.val) := by
      unfold vel cols
      fun_prop
    simpa only [vel_eq] using! hm
  have hx : HasDerivAt X (v (X t)) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    apply tendsto_subtype_rng.mpr
    rw [vel_eq] at hX
    exact hasDerivAt_iff_tendsto_slope.mp hX
  have cr : Continuous (fun H : space A (ι ⊕ κ) => tr (tail H.val)) :=
    continuous_tr.comp (continuous_subtype_val.matrix_submatrix _ _)
  exact deriv_along (isOpen_Ioo.preimage continuous_snd) F.lip.locallyLipschitzOn
    (V := fun z => (v z.1,1)) (r := fun z => a * tr (tail z.1.val) * F.f z)
    (fun _ h hd => F.pde h hd.hasFDerivAt) (hx.prodMk (hasDerivAt_id' t)) ht
    ((cv.comp continuous_fst).prodMk continuous_const).continuousAt
    ((continuous_const.mul (cr.comp continuous_fst)).mul F.lip.continuous).continuousAt

end Flow
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
