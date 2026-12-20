module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Stat
import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

namespace Panels

open Window (totalVec keys)

variable {g : Gate} {neg : Bool} {A B : Window}

@[legal] lemma legal_raw (c : Book V) (p) : Legal (raw c p) := by unfold raw; legal

private theorem chain (pos : 0 < V.dim) {x y z : Path → V.Flag}
    (lx : Legal x) (ly : Legal y) (lz : Legal z)
    (hxy : precision.Tiny ((ravg fun l => (x l).d (y l) ^ 2)/V.dim).val)
    (hyz : precision.Tiny ((ravg fun l => (y l).d (z l) ^ 2)/V.dim).val) :
    HasSt ((ravg fun l => (x l).d (z l) ^ 2)/V.dim) 0 := by
  have hi : (ravg fun l => (x l).d (z l) ^ 2)/V.dim ≤
      2 * (((ravg fun l => (x l).d (y l) ^ 2)/V.dim) + ((ravg fun l => (y l).d (z l) ^ 2)/V.dim)) := by
    rw [← add_div, ← mul_div_assoc, ← ravg_add (by legal) (by legal), ← ravg_mul _ (by legal)]
    refine div_le_div_of_nonneg_right (ravg_mono (by legal) (by legal) (fun l => ?_)) pos.le
    unfold HX.Obj.Flag.d
    generalize (x l).finePt = X; generalize (y l).finePt = Y; generalize (z l).finePt = Z
    nlinarith [X.d_triangle Y Z, X.d_nonneg Z, sq_nonneg (X.d Y - Y.d Z)]
  have lo : 0 ≤ (ravg fun l => (x l).d (z l) ^ 2)/V.dim :=
    div_nonneg ((ravg_const 0).symm.le.trans (ravg_mono (by legal) (by legal) (fun _ => sq_nonneg _)))
      pos.le
  apply HasSt.val.mp
  apply HasSt.zero.of_approx
  rtrop

lemma moment_keep (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    P.Moment (g,totalVec neg B) (1,totalVec neg A) (fun z => (z.1-z.2)^2) 0 := by
  obtain ⟨b,q,e,sp,pr⟩ := split_compress h
  refine ⟨_, ?_, fun _ => Stat.dist⟩
  refine ⟨by legal,0,?_,by simp⟩
  simp only [raw,e,relay_one]
  apply chain P.dim_pos (y := fun l => c.flag (vector (totalVec neg B)) (relay (sew b) l))
    (by legal) (by legal) (by legal)
  · have eq (l : Path) : relay (q * sew b) l = relay q (relay (sew b) l) := by standardize; rfl
    simp_rw [eq]
    rw [ravg_relay (f := fun l =>
      (c.flag (vector (totalVec neg B)) (relay q l)).d (c.flag (vector (totalVec neg B)) l) ^ 2)
      (by legal), vector_total]
    cases neg
    · exact c.keep_pos _ _ (full_mem _) pr
    · rw [subset_opp] at pr
      exact c.keep_neg _ _ (full_mem _) pr
  · rw [← sp]
    exact c.cov (vector_mod _) _

lemma panel_keep (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y))
    {x y : ℝ} (xy : x < y) :
    P.panel (1,totalVec neg B,y) ≤ ρ g (P.panel (1,totalVec neg A,x)) := by
  rw [← P.rotate g]
  apply (ρ g).toOrderIso.monotone
  have w := ((P.moment_rect _ _ y x).smul ((y-x)^2)).mono (P.moment_keep h) (fun z => by
    simp only [Pi.smul_apply,Set.indicator,smul_eq_mul]
    split
    · next hz =>
      simp only [Pi.one_apply,mul_one]
      have hy : y ≤ z.1 := hz.1
      have hx : z.2 < x := hz.2
      gcongr
    · simp only [mul_zero]; positivity)
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right w (by positivity)).antisymm (gap_nonneg _ _))

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
