module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SmoothCost

/-!
# Real-place unit prices: continuity of predictions, finite cost and cloning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

structure RealExperiment (D : Type) [Group D] [TopologicalSpace D]
    [MeasurableSpace D] [Setup D] extends Experiments D where
  ordinary : toExperiments.Ordinary
  contact : toExperiments.Contact

namespace RealExperiment

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
variable (E : RealExperiment D)

abbrev trial (I : Type) [Finite I] := E.atPrice (fun _ : I => 1)

variable [BallGeometry D] [AtInfinity D] {I : Type} [Finite I]

abbrev fee (i j : I) (u : (E.trial I).space) := costE ((E.trial I).S i j u)

local notation "d₀" => costE (diagonal D)
local notation "ofR" => ENNReal.ofReal

lemma rt (u : (E.trial I).space) :
    RawTriangle (fun i j => (E.trial I).S i j u) :=
  (E.ordinary.good _ (fun _ => zero_lt_one)).rawTriangle u

include E in
lemma diagonal_cont : Continuous d₀ ∧ d₀ 1 = 0 := by
  obtain ⟨u⟩ : Nonempty (E.trial Unit).space := inferInstance
  rw [← (E.rt u).diag ()]
  exact ⟨(E.rt u).continuity ..,(E.rt u).same_zero ..⟩

omit [BallGeometry D] in
lemma cont {i j : I} (ne : i ≠ j) {f} (hf : NTest off f) :
    Continuous (fun u => ofR ((E.trial I).score i j f u)) :=
  ENNReal.continuous_ofReal.comp ((E.ordinary.good _ (fun _ => zero_lt_one)).continuous
    ⟨i,j,f,ne, by rwa [allowed_one]⟩)

include E in
lemma near (x : D) {a b : ℝ≥0∞} (h : a < b) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, a + radius y * d₀ (y⁻¹*z) < b := by
  have t : Tendsto (fun p : D × D => radius p.1 * d₀ (p.1⁻¹*p.2)) (𝓝 (x,x)) (𝓝 0) := by
    have f := continuous_fst.tendsto (x,x)
    have g := continuous_snd.tendsto (x,x)
    simpa [E.diagonal_cont.2] using
      radius_tendsto_mul f (E.diagonal_cont.1.continuousAt.tendsto.comp (f.inv.mul g))
  have t' := t.const_add a
  rw [add_zero] at t'
  obtain ⟨V,v,W,w,s⟩ := mem_nhds_prod_iff.mp (t' (gt_mem_nhds h))
  obtain ⟨U,e,o,m⟩ := mem_nhds_iff.mp (inter_mem v w)
  exact ⟨U,o,m,fun y hy z hz => s (show (y,z) ∈ V ×ˢ W from ⟨(e hy).1,(e hz).2⟩)⟩

lemma continuity (i j : I) : Continuous (Function.uncurry (E.fee i j)) := by
  by_cases ne : i = j
  · subst j
    have eq : Function.uncurry (E.fee i i) = fun p => d₀ p.2 :=
      funext fun ⟨u,x⟩ => by simp [Function.uncurry,fee,(E.rt u).diag]
    rw [eq]; exact E.diagonal_cont.1.comp continuous_snd
  refine continuous_iff_continuousAt.mpr (fun (u,x) => ?_)
  have c : Continuous (E.fee i j u) := (E.rt u).continuity i j
  have bump (U : Set D) (o : IsOpen U) (m : x ∈ U) :
      ∃ f : D → ℝ, NTest off f ∧ (∀ y, f y ≠ 0 → y ∈ U) ∧ ∫ y, f y ∂vol = (1:ℝ) := by
    obtain ⟨f,hf,ef⟩ := exists_bump (o.inter isOpen_off)
      (mem_closure_iff.mp (dense_off x) U o m)
    exact ⟨f,hf.mono inter_subset_right,fun _ h => (hf.mem h).1,ef⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨d,ad,hd⟩ := exists_between ha
    obtain ⟨b,ab,bd⟩ := exists_between ad
    obtain ⟨U,o,m,h⟩ := E.near x ab
    obtain ⟨f,hf,s,ef⟩ := bump _ (o.inter (isOpen_lt continuous_const c)) ⟨m,hd⟩
    have l : ofR ((E.trial I).score i j f u) < weightE D b :=
      ((E.rt u).score_le (i:=i) (j:=j) hf ef
        (fun y hy => (show d < E.fee i j u y from (s y hy).2).le)).trans_lt
          (weightE_strictAnti bd)
    filter_upwards [((E.cont ne hf).comp continuous_fst).continuousAt (gt_mem_nhds l),
      continuous_snd.continuousAt (o.mem_nhds m)] with ⟨v,y⟩ hv hy
    by_contra! cheap
    apply not_le_of_gt (show ofR ((E.trial I).score i j f v) < weightE D b from hv)
    exact (E.rt v).le_score hf ef (fun z hz =>
      ((E.rt v).error i j y z).trans
        ((add_le_add cheap le_rfl).trans (h y hy z (s z hz).1).le))
  · obtain ⟨a,la,ab⟩ := exists_between hb
    obtain ⟨d,hd,da⟩ := exists_between la
    obtain ⟨U,o,m,h⟩ := E.near x ab
    obtain ⟨f,hf,s,ef⟩ := bump _ (o.inter (isOpen_lt c continuous_const)) ⟨m,hd⟩
    have l : weightE D a < ofR ((E.trial I).score i j f u) :=
      (weightE_strictAnti da).trans_le ((E.rt u).le_score hf ef
        (fun y hy => (show E.fee i j u y < d from (s y hy).2).le))
    filter_upwards [((E.cont ne hf).comp continuous_fst).continuousAt (lt_mem_nhds l),
      continuous_snd.continuousAt (o.mem_nhds m)] with ⟨v,y⟩ hv hy
    by_contra! high
    apply not_le_of_gt (show weightE D a < ofR ((E.trial I).score i j f v) from hv)
    refine (E.rt v).score_le hf ef (fun z hz => ?_)
    by_contra! cheap
    exact (h z (s z hz).1 y hy).not_ge (high.trans (((E.rt v).error i j z y).trans
      (add_le_add cheap.le le_rfl)))

lemma near_upper {i j : I} (ne : i ≠ j) {b : ℝ} (hb : 1 < b) :
    ∃ f : D → ℝ, Continuous ((E.trial I).score i j f) ∧
      (E.trial I).mean.expect ((E.trial I).score i j f) = 1 ∧
      ∀ u, (E.trial I).score i j f u ≤ b := by
  obtain ⟨a,ha,hb'⟩ : ∃ a : ℝ≥0∞, a < 1 ∧ weightE D a < ofR b := by
    have e : weightE D 1 < ofR b := by
      simpa [weightE] using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < b)).mpr hb
    exact ((show ∀ᶠ a : ℝ≥0∞ in 𝓝[<] 1, a < 1 from self_mem_nhdsWithin).and
      ((((continuous_weightE (D := D)).tendsto 1).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds e))).exists
  let V := {x : D | 0 < time x ∧ a + radius x < 1}
  have v : IsOpen V := (isOpen_lt continuous_const continuous_time).inter
    (isOpen_lt (continuous_const.add (ENNReal.continuous_ofReal.comp continuous_radial)) continuous_const)
  have nv : V.Nonempty := by
    have t : Tendsto (fun x : D => a + radius x) (comap time atTop) (𝓝 a) := by
      simpa using (ENNReal.tendsto_ofReal (radial_far (D:=D))).const_add a
    exact ((tendsto_comap.eventually (eventually_gt_atTop 0)).and
      (t.eventually (gt_mem_nhds ha))).exists
  obtain ⟨f,hf,ef⟩ := exists_bump v nv
  have sub : V ⊆ off := fun _ h => h.1.ne'
  let p : Probe D (fun _ : I => 1) := ⟨i,j,f,ne,by rw [allowed_one]; exact hf.mono sub⟩
  refine ⟨f,(E.ordinary.good _ (fun _ => zero_lt_one)).continuous p,
    (E.ordinary.avg _ (fun _ => zero_lt_one) p).trans (Eq.trans ?_ ef),fun u => ?_⟩
  · change (∫ x, min 1 (scale x * 1) * f x ∂vol) = _
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases z : f x = 0
    · simp [z]
    · have : 1 ≤ scale x := Real.one_le_exp (hf.mem z).1.le
      simp [this]
  · apply (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp
    refine le_trans ((E.rt u).score_le (hf.mono sub) ef (fun x hx => ?_)) hb'.le
    rw [(E.rt u).eq_raw i j (sub (hf.mem hx))]
    exact le_of_not_ge (fun l => (hf.mem hx).2.not_ge
      (((E.rt u).lower i j (sub (hf.mem hx))).trans (add_le_add l le_rfl)))

private lemma no_bad (X : Ensemble) {s : Set X.space} (c : IsClosed s)
    (h : ∀ a : ℝ, 1 < a → ∃ f, Continuous f ∧ X.mean.expect f = 1 ∧
      (∀ v, f v ≤ a) ∧ ∀ v, v ∉ s → f v = 0) (u) : u ∈ s := by
  by_contra no
  obtain ⟨g,z,p,b⟩ := exists_continuous_zero_one_of_isClosed c
    isClosed_singleton (disjoint_singleton_right.mpr no)
  have pos := X.full g g.continuous (fun v => (b v).1)
    ⟨u, by simp [p (show u ∈ ({u} : Set _) from rfl)]⟩
  obtain ⟨a,al,ah⟩ := exists_between (lt_add_of_pos_right 1 pos)
  obtain ⟨f,cf,ef,hf,n⟩ := h a al
  apply ah.not_ge
  rw [← ef, ← Mean.expect_add]
  refine X.mean.le (cf.add g.continuous) (fun v => ?_)
  by_cases e : v ∈ s
  · rw [show g v = 0 from z e,add_zero]; exact hf v
  · rw [n v e,zero_add]; exact (b v).2.trans al.le

lemma fee_at (i j : I) (x : D) : Continuous (fun u => E.fee i j u x) :=
  (E.continuity i j).comp (continuous_id.prodMk continuous_const)

lemma bound (i j : I) (u : (E.trial I).space) (x : D) :
    E.fee i j u x ≤ 1 + radius x := by
  by_cases ne : i = j
  · subst j
    have := (right_off x).neBot
    refine le_of_tendsto_of_tendsto ((E.rt u).ext_limit i i x)
      (((ENNReal.tendsto_ofReal (continuous_radial.tendsto x)).mono_left
        nhdsWithin_le_nhds).const_add 1) ?_
    filter_upwards [self_mem_nhdsWithin] with _ hx using (E.rt u).same i hx
  by_contra no
  have c := E.fee_at i j x
  refine no (no_bad (E.trial I).toEnsemble
    (isClosed_le c (continuous_const (y := 1 + radius x))) ?_ u)
  intro a al
  obtain ⟨f,cf,ef,hf⟩ := E.near_upper ne al
  refine ⟨_,cf,ef,hf,fun v hv => ?_⟩
  have z : (E.trial I).S i j v = 0 := by
    by_contra h
    exact hv ((E.rt v).boundE h x)
  simp [Edges.score,z]

lemma fee_fin (i j : I) (u : (E.trial I).space) (x : D) :
    E.fee i j u x < ∞ :=
  (E.bound i j u x).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

lemma clone : ∃ u : (E.trial (Fin 2)).space, E.fee 0 1 u 1 = 0 := by
  obtain ⟨u,-,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (E.fee_at (0:Fin 2) 1 1).continuousOn
  refine ⟨u,?_⟩
  by_contra ne
  obtain ⟨a,p,ha⟩ := exists_between (pos_iff_ne_zero.mpr ne)
  obtain ⟨U,o,m,hi⟩ := E.near 1 ha
  obtain ⟨b,bp,ba⟩ := exists_between p
  let V := {x : D | 0 < time x ∧ x ∈ U ∧ d₀ x < b}
  have vd : IsOpen {x | d₀ x < b} := isOpen_lt E.diagonal_cont.1 continuous_const
  have v : IsOpen V := (isOpen_lt continuous_const continuous_time).inter (o.inter vd)
  have nv : V.Nonempty := by
    have t : Tendsto (shift D) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((continuous_shift (D:=D)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s,ps,us⟩ := (Filter.eventually_and.mpr
      ⟨(show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin),
        t ((o.inter vd).mem_nhds ⟨m,(E.diagonal_cont.2.trans_lt bp)⟩)⟩).exists
    exact ⟨_,by rw [time_shift];exact ps,us⟩
  obtain ⟨f,hf,ef⟩ := exists_bump v nv
  have off' : NTest off f := hf.mono (fun _ hx => hx.1.ne')
  obtain ⟨w,e⟩ := E.contact f (hf.mono (fun _ hx => hx.1))
  apply (weightE_strictAnti (D:=D) ba).not_ge
  calc
    _ ≤ ofR (∫ x, f x ∂((E.trial (Fin 2)).S 0 0 w)) :=
      (E.rt w).le_score off' ef (fun x hx => by rw [(E.rt w).diag]; exact (hf.mem hx).2.2.le)
    _ ≤ ofR (∫ x, f x ∂((E.trial (Fin 2)).S 0 1 w)) := by
      rw [(E.rt w).diag,diagonal,off'.restrict]
      exact ENNReal.ofReal_le_ofReal e
    _ ≤ _ := (E.rt w).score_le off' ef (fun x hx => by
      refine le_of_not_ge (fun l => (hi x (hf.mem hx).2.1 1 m).not_ge ?_)
      exact (h (mem_univ w)).trans (((E.rt w).error 0 1 x 1).trans (add_le_add l le_rfl)))

end RealExperiment

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
