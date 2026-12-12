module

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Fibers

/-!
# The cusp band

Topology and Betti continuation in the punctured disk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open Premeasurement Curves Metric
open scoped unitInterval

section

variable {U : Set ℂ} {x y z : U} {R ε : ℝ}

/-- Path stays below a radius. -/
def Below (p : Path x y) (R : ℝ) := ∀ t, ‖(p t : ℂ)‖ < R

lemma Below.source {p : Path x y} (hp : Below p R) : ‖(x : ℂ)‖ < R := by simpa using hp 0
lemma Below.target {p : Path x y} (hp : Below p R) : ‖(y : ℂ)‖ < R := by simpa using hp 1

lemma Below.trans {p : Path x y} {q : Path y z} (hp : Below p R) (hq : Below q R) :
    Below (p.trans q) R := by
  intro t
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

lemma Below.symm {p : Path x y} (hp : Below p R) : Below p.symm R := fun _ => hp _

/-- U contains the punctured disk (and omits zero). -/
structure Band (U : Set ℂ) (R : ℝ) : Prop where
  nz : ∀ z : U, (z : ℂ) ≠ 0
  mem : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ < R → z ∈ U

namespace Band

private def pinch (ε : ℝ) (s : I) (w : ℂ) : ℂ :=
  (ε / max ε (s * ‖w‖)) • w

section
variable (hε : 0 < ε)
include hε

private lemma pinch_cts : Continuous (fun p : I × ℂ => pinch ε p.1 p.2) :=
  (continuous_const.div (by fun_prop) (fun _ => ne_of_gt (hε.trans_le (le_max_left ..)))).smul
    continuous_snd

private lemma pinch_le (s : I) (w : ℂ) : ‖pinch ε s w‖ ≤ ‖w‖ := by
  rw [pinch, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (le_max_left ..) (by positivity))

private lemma pinch_ne (s : I) {w : ℂ} (hw : w ≠ 0) : pinch ε s w ≠ 0 :=
  smul_ne_zero (by positivity) hw

private lemma pinch_fixed (s : I) {w : ℂ} (hw : ‖w‖ ≤ ε) : pinch ε s w = w := by
  rw [pinch, max_eq_left ((mul_le_of_le_one_left (norm_nonneg _) s.prop.2).trans hw),
    div_self hε.ne', one_smul]

private lemma pinch_zero (w : ℂ) : pinch ε 0 w = w := by
  rw [pinch, show (↑(0 : I) : ℝ) = 0 from rfl, zero_mul, max_eq_left hε.le, div_self hε.ne', one_smul]

private lemma pinch_end (w : ℂ) : ‖pinch ε 1 w‖ ≤ ε := by
  rw [pinch, norm_smul, show (↑(1 : I) : ℝ) = 1 from rfl, one_mul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hε.le

end

variable (b : Band U R)
include b

lemma joined (hx : ‖(x : ℂ)‖ < R) (hy : ‖(y : ℂ)‖ < R) : ∃ p : Path x y, Below p R := by
  obtain ⟨p,hp⟩ := (isPathConnected_compl_singleton_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).joinedIn x (b.nz x) y (b.nz y)
  let ε := max ‖(x : ℂ)‖ ‖(y : ℂ)‖
  have hε : 0 < ε := (norm_pos_iff.mpr (b.nz x)).trans_le (le_max_left ..)
  have g (t : I) : ‖pinch ε 1 (p t)‖ < R := (pinch_end hε _).trans_lt (max_lt hx hy)
  refine ⟨{ toFun := fun t => ⟨_, b.mem (pinch_ne hε 1 (hp t)) (g t)⟩
            continuous_toFun := ((pinch_cts hε).comp (continuous_const.prodMk p.continuous)).subtype_mk _
            source' := Subtype.ext ?_
            target' := Subtype.ext ?_ }, g⟩
  · simpa using pinch_fixed hε 1 (le_max_left ..)
  · simpa using pinch_fixed hε 1 (le_max_right ..)

lemma shrink {p : Path x y} (hp : Below p R)
    (hx : ‖(x : ℂ)‖ ≤ ε) (hy : ‖(y : ℂ)‖ ≤ ε) :
    ∃ q : Path x y, p.Homotopic q ∧ Below q R ∧ ∀ t, ‖(q t : ℂ)‖ ≤ ε := by
  have hε := (norm_pos_iff.mpr (b.nz x)).trans_le hx

  have g (s t : I) : ‖pinch ε s (p t)‖ < R := (pinch_le hε ..).trans_lt (hp t)
  let H : C(I × I, U) :=
    ⟨fun v => ⟨_, b.mem (pinch_ne hε _ (b.nz _)) (g v.1 v.2)⟩,
      ((pinch_cts hε).comp (continuous_fst.prodMk
        (p.continuous.subtype_val.comp continuous_snd))).subtype_mk _⟩
  have f (s : I) : H (s,0) = x := Subtype.ext (by simpa [H] using pinch_fixed hε s hx)
  have e (s : I) : H (s,1) = y := Subtype.ext (by simpa [H] using pinch_fixed hε s hy)
  refine ⟨{ toFun := fun t => H (1,t)
            continuous_toFun := by fun_prop
            source' := f _
            target' := e _ },
          ?_, g 1, fun t => pinch_end hε (p t)⟩
  refine ⟨{ toContinuousMap := H
            map_zero_left := fun t => Subtype.ext (pinch_zero hε _)
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  rintro s t (rfl|rfl)
  · exact (f s).trans p.source.symm
  · exact (e s).trans p.target.symm

end Band
end

section

open Betti

variable {A : Type} [CommRing A] {n r : ℕ}
variable (S : Scene n r A) (s : A →+* ℂ)

lemma band_of_poles (R : ℝ) (hR : ∀ t ∈ S.poles s, t ≠ 0 → R ≤ ‖t‖) :
    Band (S.plane s) R where
  nz := S.not_zero
  mem hz h := fun hp => (hR _ hp hz).not_gt h

variable [StiffGeometry]

variable (R : ℝ) (k : Type) [CommRing k]

/-- A locally constant section on the band. Values off the band are immaterial. -/
structure Echo where
  val (x : S.plane s) : S.B s x k
  tr {x y : S.plane s} {p : Path x y} : Below p R →
    S.tr s k (.mk p) (val x) = val y

variable {S s R k} {x y : S.plane s} {p : Path x y} {ε : ℝ}

lemma tr_over {V : Set ℂ} (v : S.Over s V k) (h : ∀ t, (p t : ℂ) ∈ V)
    (hx : (x : ℂ) ∈ V) (hy : (y : ℂ) ∈ V) :
    S.tr s k (.mk p) (S.eval s k hx v) = S.eval s k hy v :=
  (S.stiff s).tr_ev _ _ _ (probe s V)
    ⟨_, p.continuous.subtype_val.subtype_mk h⟩ (fun _ => rfl)
    (Subtype.ext (congrArg (fun z : S.plane s => z.val) p.source))
    (Subtype.ext (congrArg (fun z : S.plane s => z.val) p.target)) v

variable (b : Band (S.plane s) R) (v : S.Over s (closedBall 0 ε) k)
include b

lemma tr_closedBall (hp : Below p R)
    (hx : (x : ℂ) ∈ closedBall 0 ε) (hy : (y : ℂ) ∈ closedBall 0 ε) :
    S.tr s k (.mk p) (S.eval s k hx v) = S.eval s k hy v := by
  obtain ⟨q,hq,-,h⟩ := b.shrink hp (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
  have e : Path.Homotopic.Quotient.mk p = .mk q := Quotient.sound hq
  rw [e]
  exact tr_over v (fun t => mem_closedBall_zero_iff.mpr (h t)) hx hy

lemma echo_eval_aux (hx : (x : ℂ) ∈ closedBall 0 ε)
    (hxR : ‖(x : ℂ)‖ < R) (z : S.plane s) :
    ∃ a : S.B s z k, ∀ p : Path x z, Below p R →
      S.tr s k (.mk p) (S.eval s k hx v) = a := by
  by_cases hz : ‖(z : ℂ)‖ < R
  · obtain ⟨p,hp⟩ := b.joined hxR hz
    refine ⟨S.tr s k (.mk p) (S.eval s k hx v), fun q hq => ?_⟩
    have h := tr_closedBall b v (hq.trans hp.symm) hx hx
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Scene.tr_trans,
      Scene.tr_symm,LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq] at h
    exact h
  · exact ⟨0, fun _ hp => (hz hp.target).elim⟩

lemma echo_eval (hx : (x : ℂ) ∈ closedBall 0 ε) (hxR : ‖(x : ℂ)‖ < R) :
    ∃ e : Echo S s R k, ∀ (z : S.plane s) (hz : (z : ℂ) ∈ closedBall 0 ε), ‖(z : ℂ)‖ < R →
      e.val z = S.eval s k hz v := by
  choose a ha using echo_eval_aux b v hx hxR
  refine ⟨⟨a,?_⟩, ?_⟩
  · intro y z p hp
    obtain ⟨q,hq⟩ := b.joined hxR hp.source
    rw [← ha _ _ (hq.trans hp), ← ha _ _ hq, Path.Homotopic.Quotient.mk_trans, Scene.tr_trans]
    rfl
  · intro z hz hzR
    obtain ⟨p,hp⟩ := b.joined hxR hzR
    exact (ha z p hp).symm.trans (tr_closedBall b v hp hx hz)

/-- Echo agreeing with the shining germ. -/
def Echo.Match (e : Echo S s R k) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∃ h0 : (0 : ℂ) ∈ closedBall 0 ε, ∃ v : S.Over s (closedBall 0 ε) k,
      Shines s S.beacon h0 v ∧
      ∀ (z : S.plane s) (hz : (z : ℂ) ∈ closedBall 0 ε), ‖(z : ℂ)‖ < R →
        e.val z = S.eval s k hz v

variable (k) in
lemma brought_echo {w : S.B s x ℤ} (h : Brought S s R x w) :
    ∃ e : Echo S s R k, e.Match ∧ e.val x = S.coeff s x ℤ k w := by
  obtain ⟨ε,h0,v,hv,y,hy,p,hp,rfl⟩ := h
  change Below p R at hp
  have hε := (norm_pos_iff.mpr (b.nz y)).trans_le (mem_closedBall_zero_iff.mp hy)
  obtain ⟨u,hu,e⟩ : ∃ u : S.Over s (closedBall 0 ε) k, Shines s S.beacon h0 u ∧
      S.coeff s y ℤ k (S.eval s ℤ hy v) = S.eval s k hy u := by
    refine ⟨_, hv.post (algebraMap ℤ k), ?_⟩
    rw [Scene.coeff, Cell.castB_apply]
    exact Cell.postS_evB ..
  obtain ⟨a,ha⟩ := echo_eval b u hy hp.source
  refine ⟨a,⟨ε,hε,h0,u,hu,ha⟩, ?_⟩
  rw [S.coeff_tr,e,← ha y hy hp.source,a.tr hp]

omit [StiffGeometry] in
lemma Band.exists_small (hR : 0 < R) (hε : 0 < ε) :
    ∃ x : S.plane s, ‖(x : ℂ)‖ < R ∧ (x : ℂ) ∈ closedBall 0 ε := by
  obtain ⟨d,hd,h⟩ := exists_between (lt_min hR hε)
  have e : ‖(d : ℂ)‖ = d := by simp [hd.le]
  have h' : ‖(d : ℂ)‖ < R := e.le.trans_lt (lt_min_iff.mp h).1
  exact ⟨⟨d,b.mem (Complex.ofReal_ne_zero.mpr hd.ne') h'⟩, h', mem_closedBall_zero_iff.mpr
    (e.le.trans (lt_min_iff.mp h).2.le)⟩

lemma exists_brought_of_disk (hε : 0 < ε)
    {h0 : (0 : ℂ) ∈ closedBall 0 ε} {v : S.Over s (closedBall 0 ε) ℤ}
    (hv : Shines s S.beacon h0 v) (hx : ‖(x : ℂ)‖ < R) :
    ∃ a, Brought S s R x a := by
  obtain ⟨y,hy,hy'⟩ := b.exists_small ((norm_nonneg _).trans_lt hx) hε
  obtain ⟨p,hp⟩ := b.joined hy hx
  exact ⟨_, ε,h0,v,hv,y,hy',p,hp,rfl⟩

omit b [StiffGeometry]

open Filter Topology

lemma exists_clear (S : Scene n r A) (s : A →+* ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ S.poles s, t ≠ 0 → R ≤ ‖t‖ := by
  have h : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ t ∈ S.poles s, t ≠ 0 → R ≤ ‖t‖ := by
    refine (Finset.eventually_all ..).mpr (fun t _ => ?_)
    by_cases ht : t = 0
    · exact Eventually.of_forall fun _ nt => (nt ht).elim
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (ge_mem_nhds (norm_pos_iff.mpr ht))] with R h _ using h
  exact (Eventually.and (show ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R from self_mem_nhdsWithin) h).exists

end

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
