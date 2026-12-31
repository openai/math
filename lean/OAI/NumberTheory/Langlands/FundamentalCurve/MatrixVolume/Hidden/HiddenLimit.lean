module
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Hidden
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Slope
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Mean

/-! Flat slice satisfies the transport equation by limiting losses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Hidden
open Discrete

variable (L : Laws A a V) (hx : Column A x)

private lemma norm_U (r) : ‖L.U r‖ = Real.sqrt n := by
  have h : (L.U r * (L.U r)ᴴ).trace.re = n := by
    rw [show L.U r * (L.U r)ᴴ = (1 : Mat n) from L.U_unit r]
    simp
  simp [trace,mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,sq] at h
  rw [Real.sqrt_eq_rpow]
  exact (frobenius_norm_def _).trans (by simp [sq,h])

private lemma limit_turn : Column A x → ∃ y, Column A y ∧ sqr y = sqr x ∧
    Tendsto (fun k : ℕ => turn x (L.U k)) u (𝓝 y) := by
  intro hx
  let m := fun k : ℕ => L.U k
  have h : (u.map m : Filter (Mat n)) ≤ 𝓟 (Metric.closedBall 0 (Real.sqrt n)) := by
    apply le_principal_iff.mpr
    change ∀ᶠ k in u, m k ∈ Metric.closedBall 0 _
    exact Eventually.of_forall fun k => by simp [m,norm_U]
  obtain ⟨U,_,hU⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ h
  have hu : U ∈ A := A.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto
    (show Tendsto m u (𝓝 U) from hU) (Eventually.of_forall fun _ => L.U_mem _)
  have ht : Continuous (turn x) := by unfold turn; fun_prop
  have hlim := (ht.tendsto U).comp (show Tendsto m u (𝓝 U) from hU)
  refine ⟨_,hx.turn hu,?_,hlim⟩
  have hc : Continuous (sqr (ι := ι) (n := n)) := by unfold sqr; fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp hlim) tendsto_const_nhds
    (Eventually.of_forall fun _ => L.sqr_turn ..)

variable [Fintype ι] {s : ℝ} {p : ℕ → Unit → ℕ} {d : space A ι}

private theorem loss_long (hs : s ∈ Icc (0:ℝ) 1) (hp : Approx (u : Filter ℕ) N p s)
    {D : space A ι →L[ℝ] ℝ} (hd : HasFDerivAt (fun d => g L hx (d,s)) D d) :
    Tendsto (fun k => (frame hx a k (p k)).loss V a d (turn x (L.U k)) k) u
      (𝓝 (D hx.sqr.vec)) := by
  let F k := frame hx a k (p k)
  let yk := fun k : ℕ => turn x (L.U k)
  have hyk k : Column A (yk k) := hx.turn (L.U_mem k)
  have hbig : Tendsto (fun k : ℕ => (k : ℝ)) u atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨y,hy,he,hlim⟩ := limit_turn L hx
    have he' : hy.sqr.vec = hx.sqr.vec := Subtype.ext he
    have hh : IsLUB (loss L hx s d y '' Ioi 0) (D hx.sqr.vec) := by
      let B := limitFrame L hx hs hp
      have hd' : HasFDerivAt B.f D d := hd
      rw [← hd'.fderiv, ← he']
      exact B.isLUB L hd'.differentiableAt hy
    obtain ⟨_,⟨t,_,rfl⟩,hb',_⟩ := hh.exists_between hb
    filter_upwards [(lim_loss L hx hs hp d hy hyk hlim t).eventually (lt_mem_nhds hb'),
      hbig.eventually (eventually_ge_atTop t)] with k hk ht
    exact hk.trans_le (L.loss_mono (herm ((F k).apply d)) (hyk k).pad ht)
  · intro b hb
    obtain ⟨r,hr,hb'⟩ := (eventually_mem_nhdsWithin.and
      ((slope_forward hd hx.sqr.vec).eventually (gt_mem_nhds hb))).exists
    have hlim := ((lim L hx hs hp (d + r • hx.sqr.vec) _ tendsto_const_nhds).sub
      (lim L hx hs hp d _ tendsto_const_nhds)).div_const r
    filter_upwards [hlim.eventually (gt_mem_nhds hb'),hbig.eventually (eventually_gt_atTop 0)]
      with k hk hk'
    refine lt_of_le_of_lt ?_ hk
    have he : sqr (Sum.elim (yk k) 0) = (attach hx.sqr.vec.val 0 0 : Sq n (ι ⊕ (F k).κ)) := by
      rw [Herm.coe_vec, ← L.sqr_turn x k]
      ext (i|i) (j|j) : 1
      · rfl
      all_goals simp [sqr,attach]
    have h := L.loss_forward (herm ((F k).apply d)) (hyk k).pad hk' hr
    rw [he, ← Frame.shift] at h
    exact h

private lemma diff (d : space A ι) {k : ℕ} (hk : 0 < k) (p : Unit → ℕ) :
    difference ((flow L ι).step k ((embed hx).apply d)) (N k) p () =
      -(frame hx a k p).loss V a d (turn x (L.U k)) k := by
  let H : Sq n (ι ⊕ Unit) := ((embed hx).apply d).val
  change difference (V.run a (Rows.plain n ι) (N k) H) _ _ _ = _
  have hw : width a H (.inr ()) = 0 := by
    change a * theta (0 : Mat n) = 0
    simp
  have hp : L.probe (Rows.plain n ι) (N k) p H () =
      Sum.elim (turn x (L.U k)) 0 := by
    funext i; cases i <;>
      simp [Laws.probe,turn,Rows.push,Rows.run,Rows.join,Rows.plain,Ticket.map,
        Ticket.basic,N,column,H,embed,Frame.apply,attach,col]
  rw [L.difference_run (N := N k) (Rows.bound_plain ..).ok (show Herm A H from herm _) _ () hk,
    hw, zero_mul, zero_add, zero_sub, hp, Frame.loss, frame_mat]
  rfl

private lemma transport (hs : s ∈ Ioo (0:ℝ) 1)
    {D : space A ι × ℝ →L[ℝ] ℝ} (hd : HasFDerivAt (g L hx) D (d,s)) :
    D (hx.sqr.vec,1) = 0 := by
  have hd₁ := HasFDerivAt.comp (f := fun d => (d,s)) d hd
    ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..))
  have hd₂ := HasFDerivAt.comp_hasDerivAt (f := fun s => (d,s)) s hd
    ((hasDerivAt_const ..).prodMk (hasDerivAt_id' s))
  have h : D (0,1) = ∑ _ : Unit, - D (hx.sqr.vec,0) := by
    refine (flow L ι).evolution.time_at ((embed hx).apply d) ⟨hs.1.le,hs.2⟩ hd₂
      (fun _ => - D (hx.sqr.vec,0)) ?_
    intro p hp _
    refine (loss_long L hx ⟨hs.1.le,hs.2.le⟩ hp hd₁).neg.congr' ?_
    filter_upwards [(big ()).eventually (eventually_gt_atTop 0)] with k hk
    exact (diff L hx d hk (p k)).symm
  rw [show (hx.sqr.vec,(1:ℝ)) = (hx.sqr.vec,0) + (0,1) by simp, map_add, h]
  simp

private lemma initial (d : space A ι) : g L hx (d,0) = V.v d.val := by
  refine tendsto_nhds_unique_of_eventuallyEq ((flow L ι).limit_zero ((embed hx).apply d))
    tendsto_const_nhds (Eventually.of_forall fun _ => ?_)
  change V.v ((Rows.plain n ι).mat a d.val) = _
  rw [Rows.mat_plain]

private lemma final_eq (d : space A ι) : g L hx (d,1) = V.v (d.val - sqr x) := by
  let X := fun t : ℝ => (d + (t-1) • hx.sqr.vec,t)
  have hc : Continuous (g L hx ∘ X) :=
    (lip L hx).continuous.comp (by unfold X; fun_prop)
  have he : (g L hx ∘ X) 1 = (g L hx ∘ X) 0 := by
    refine ends_eq zero_le_one hc.continuousOn fun t ht => ?_
    refine deriv_along (isOpen_Ioo.preimage continuous_snd) ((lip L hx).locallyLipschitzOn)
      (V := fun _ => (hx.sqr.vec,1)) (r := fun _ => 0)
      (fun y hy hd => transport L hx hy hd.hasFDerivAt) ?_ ht
      continuousAt_const continuousAt_const
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id' t)
    have h' : HasDerivAt (fun t => t-1) 1 t := (hasDerivAt_id' t).sub_const 1
    simpa only [one_smul] using! ((h'.smul_const hx.sqr.vec).const_add d)
  simpa [X,initial,sub_eq_add_neg] using he

include L hx in
theorem limit_hidden (hd : Herm A D) :
    Tendsto (fun k => V.v (hidden a D (copies x k (N k)))) u (𝓝 (V.v (D - sqr x))) := by
  have h := lim L hx (right_mem_Icc.mpr zero_le_one) (.one big) hd.vec _ tendsto_const_nhds
  rw [final_eq] at h
  exact h

end Hidden
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
