module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Rush
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lights
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.LFieldFrobenius

/-!
# Positive mass in fixed orbit tests

Chebotarev plus overlap windows. A violation of polarity on the orbit
gives paired windows. The positive samples are needed not just there but
also on the other orbits of frame cosets; extend using triviality there.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Langlands

open Real _root_.Filter Langlands.FinPlace Langlands.PNT
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]

public theorem late {P : FinPlace F → Prop} (h : ∀ᶠ v in degreeOne F, P v) :
    ∀ᶠ t in atTop, ∀ v : FinPlace F, v.q = v.p.val → t ≤ log v.q → P v := by
  rw [eventually_degreeOne_iff,eventually_cofinite] at h
  obtain ⟨c,hc⟩ := (h.image (fun v => log v.q)).bddAbove
  filter_upwards [eventually_gt_atTop c] with t ht v hv hq
  by_contra hn
  exact (hc ⟨v,fun e => hn (e hv),rfl⟩).not_gt (ht.trans_le hq)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {R : Rows (AbsGal F) K} {H : OpenSubgroup (AbsGal F)} {a : AbsGal F} {k : ℕ}
  {i : ClosureHom ℚ F}

theorem Lights.fires [Chebotarev] (t : Lights i R H k) (a : AbsGal F) : Fires H a := by
  let L := t.L 0
  let g := badge i L a
  let J (T : ℝ) := Set.Icc (T+1) (T+2)
  let W := elementWeight g
  have lim : Tendsto (fun T => (ideals ℚ).mass W (J T)) atTop (𝓝 (L.d : ℝ)⁻¹) := by
    simpa [show (2:ℝ)-1=1 by norm_num] using
      (Chebotarev.standard.element g).mass_window 1 2 J (fun T => .Icc (by linarith))
  have pos : 0 < (L.d : ℝ)⁻¹ := by have := L.d_pos; positivity
  refine ⟨_,half_pos pos,?_⟩
  have clear : ∀ᶠ v in degreeOne ℚ, v.Unram L :=
    ((toPrimes ℚ).eventually t.clear).degreeOne.mono fun v hv => by
      rw [← ratEquiv.symm_apply_apply v]; exact hv 0
  filter_upwards [lim.eventually (le_mem_nhds (half_lt_self pos)), late clear] with T hl hc
  let s := (ideals ℚ).window (J T)
  let D := s.filter (fun v => W v ≠ 0)
  have main (v : FinPlace ℚ) (hv : v ∈ D) :
      ∃ u : FinPlace F, u.p = v.p ∧ u.q = v.q ∧ Hit H a u.aFrob ∧ log v.q ∈ J T := by
    obtain ⟨vs,ne⟩ := Finset.mem_filter.mp hv
    have range : log v.q ∈ J T := ((ideals ℚ).mem_window bddAbove_Icc).mp vs
    obtain ⟨w,hw,he⟩ : ∃ w ∈ v.over (algebraMap ℚ L), w.arFrob ℚ = g := by
      by_contra! hn
      apply ne
      unfold W elementWeight
      rw [Finset.sum_eq_zero (fun w hw => ite_eq_right (hn w hw)), zero_div]
    rw [mem_over] at hw
    have e : w.p = v.p := by rw [←hw,p_restrict]
    obtain ⟨deg,x,hx⟩ := frobenius_label (t.over 0) w
      (hc v v.q_rat (le_trans (by linarith) range.1) w hw) ⟨a,he.symm⟩ _ rfl
    exact ⟨_, (p_restrict w _).trans e, by rw [deg,e,v.q_rat],
      ⟨x,(t.fine 0 (hx.trans he)).2.2⟩,range⟩
  choose u hu using fun v : D => main v v.prop
  have inj : Function.Injective u := fun x y eq => Subtype.ext (ratEquiv.injective
    (((hu x).1).symm.trans ((congrArg FinPlace.p eq).trans (hu y).1)))
  refine ⟨D.attach.image u,?_,hl.trans ?_⟩
  · intro v hv
    obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp,hq,hit,lo,hi⟩ := hu x
    rw [hq,hp]
    exact ⟨⟨x.val.q_rat,hit⟩,lo,hi⟩
  · rw [Finset.sum_image inj.injOn]
    change ∑ v ∈ s, log (v.q : ℝ) / v.q * W v ≤ _
    rw [← Finset.sum_subset (show D ⊆ s from Finset.filter_subset ..) (by
      intro v vs ne
      have z : W v = 0 := by_contra fun nz => ne (Finset.mem_filter.mpr ⟨vs,nz⟩)
      rw [z,mul_zero]), ← Finset.sum_attach]
    apply Finset.sum_le_sum
    intro x _
    rw [(hu x).2.1]
    exact mul_le_of_le_one_right (div_nonneg (log_nonneg
      (by exact_mod_cast x.val.q_pos)) (by positivity)) (elementWeight_le_one ..)

public theorem Hit.trans {G : Type} [Group G] [TopologicalSpace G] {J : OpenSubgroup G}
    {g a b : G} (n : J.toSubgroup.Normal) (h : Hit J b a) (h' : Hit J a g) :
    Hit J b g := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  refine ⟨x*y, ?_⟩
  rw [show x*y*g*(x*y)⁻¹*b⁻¹ =
    x*(y*g*y⁻¹*a⁻¹)*x⁻¹ * (x*a*x⁻¹*b⁻¹) by group]
  exact J.mul_mem (n.conj_mem _ hy _) hx

public theorem Hit.symm {G : Type} [Group G] [TopologicalSpace G] {J : OpenSubgroup G}
    {g a : G} (n : J.toSubgroup.Normal) (h : Hit J a g) : Hit J g a := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x⁻¹,?_⟩
  rw [show x⁻¹*a*(x⁻¹)⁻¹*g⁻¹ = x⁻¹ * (x*g*x⁻¹*a⁻¹)⁻¹ * (x⁻¹)⁻¹ by group]
  exact n.conj_mem _ (J.inv_mem hx) _

public theorem Rush.big {p : ℕ → Pace} (h : Rush p) :
    Tendsto (fun j => (p j).T) U.f atTop := by
  rw [tendsto_atTop]
  intro x
  growth [h.T]

@[expose] public def Plume (R : Rows (AbsGal F) K) (H : OpenSubgroup (AbsGal F))
    (a : AbsGal F) (P : FinPlace F → Prop) (q : Pace) : Prop :=
  Warm H a P q.T (exp (-q.η)) false ∧
  ∀ j, Warm H (R.frame j) P q.T (exp (-q.η)) true

public theorem Lights.transfer [Chebotarev] (t : Lights i R H k)
    (n : H.toSubgroup.Normal) {P : FinPlace F → Prop}
    (hs : ∀ᶠ v in degreeOne F, ¬ Hit H a v.aFrob → P v)
    (h : ¬ Dyed H a P) :
    ∃ p, Rush p ∧ ∀ᶠ j in U.f, Plume R H a P (p j) := by
  obtain ⟨p,r,w⟩ := rush_of_not_dyed (t.fires a) h
  refine ⟨p,r,(Eventually.of_forall (fun j => w j false)).and (eventually_all.mpr ?_)⟩
  intro m
  by_cases hit : Hit H (R.frame m) a
  · refine Eventually.of_forall fun j => ?_
    obtain ⟨s,good,mass⟩ := w j true
    refine ⟨s,fun v hv => ?_,mass⟩
    obtain ⟨⟨deg,hv'⟩,etc⟩ := good v hv
    exact ⟨⟨deg,hit.trans n hv'⟩,etc⟩
  obtain ⟨c,pos,hc⟩ := t.fires (R.frame m)
  have small : ∀ᶠ j in U.f, exp (-(p j).η) ≤ c := by growth [r.η,pos]
  filter_upwards [r.big.eventually (late hs),r.big.eventually hc,small] with j hl hj small
  obtain ⟨s,good,mass⟩ := hj
  refine ⟨s,fun v hv => ?_,small.trans mass⟩
  obtain ⟨gp,lo,hi⟩ := good v hv
  have ge : (p j).T ≤ log v.q := by linarith
  have hp : P v := hl _ gp.1 ge (fun h => hit (gp.2.trans n (h.symm n)))
  exact ⟨gp,iff_of_true hp rfl,ge,hi⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
