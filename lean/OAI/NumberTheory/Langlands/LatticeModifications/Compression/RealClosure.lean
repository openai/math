module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageCompare
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.TrialTools
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Ledger
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Real compression estimates

Limit passage closing the interface `RealAPI` conditional on
reading comparison and thermal estimates.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN _root_.Filter Topology
open FinLaw (unif)

variable {ι B B' : Type} [Fintype ι] [AddCommGroup B] [AddCommGroup B']
  {H : Geo finiteKit} {M : Lab finiteKit} {D : ALab finiteKit}
  {J : Mark ι B D} {w ε T : ℝ} {x : State H D.lab}
  {Z : Type} [MetricSpace Z] [Nonempty Z] [CompleteSpace Z] (p : Probe H T M Z)
  {m : Msg ι B M}


private lemma ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 / 2 :=
  (eventually_mem_set.mpr self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num)))

private lemma down : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private lemma plan [Finite B] (hm : m.Valid) (hv : J.Valid) :
    ∃ t : ℝ → Trial ι B M, Tendsto t (𝓝[>] 0) (trials m J) ∧
      ∀ᶠ ε in 𝓝[>] 0, (t ε).Good m J ε ∧ (t ε).stage.Full m.σ := by
  let : Nonempty (Trial ι B M) := ⟨(exists_trial hm hv zero_lt_one).choose⟩
  choose! t ht hf using fun (ε : ℝ) (he : 0 < ε) => exists_trial hm hv he
  exact ⟨t, tendsto_trials down (ev.mono fun _ he => ht _ he.1),
    ev.mono fun _ he => ⟨ht _ he.1, hf _ he.1⟩⟩

namespace Trial
variable {n : Msg ι B M}

private def amend (m n : Msg ι B M) (t : Trial ι B M) : Trial ι B M :=
  { t with coord := fun v => t.coord v + t.roundG m.σ (n.m v - m.m v) }

private lemma Good.amend {t : Trial ι B M} (h : t.Good m J ε) (hp : 0 ≤ ε)
    (hm : m.Valid) (σ : n.σ=m.σ) (u : n.smooth=m.smooth) :
    (t.amend m n).Good n J (ε + ε) := by
  let r v := t.roundG m.σ (n.m v - m.m v)
  have he : ε ≤ ε + ε := by linarith
  refine ⟨σ.symm ▸ h.change.mono he, fun v => ?_, fun v => ?_,
    h.valid.also σ u (fun v => add_mem (h.valid.mem v) (t.round_mem m _)), h.box.mono he⟩
  · rw [σ]
    change ‖scaled m.σ ((t.coord v).1 + (r v).1 - t.change (n.m v).1)‖ ≤ _
    rw [show t.change (n.m v).1 =
      t.change (m.m v).1 + t.change (n.m v - m.m v).1 by rw [Prod.fst_sub, map_sub, add_sub_cancel],
      add_sub_add_comm, scaled_add]
    exact (norm_add_le ..).trans (add_le_add (h.coord _) (h.round_close hm hp _))
  · change (t.coord v).2 + ((n.m v).2 - (m.m v).2) = _
    rw [h.tag, add_sub_cancel]

private def stride (m : Msg ι B M) (s : Smooth ι M) (j : ℤ) (t : Trial ι B M) : Trial ι B M :=
  { t with coord := ((t.msg m).step s j).m }

private lemma Good.stride {t : Trial ι B M} (h : t.Good m J ε) (hp : 0 ≤ ε)
    (hm : m.Valid) {s} (hs : m.smooth=some s) (j) :
    (t.stride m s j).Good (m.step s j) J (ε + ε * |s.scale.step j|) := by
  have he : ε ≤ ε + ε * |s.scale.step j| := le_add_of_nonneg_right (by positivity)
  refine ⟨h.change.mono he, fun v => ?_, h.tag, h.valid.step hm.pos hs j, h.box.mono he⟩
  change ‖scaled m.σ ((t.coord v).1 + s.offset m.σ j v -
    t.change ((m.m v).1 + s.offset m.σ j v))‖ ≤ _
  rw [map_add, add_sub_add_comm, scaled_add]
  apply (norm_add_le ..).trans
  apply add_le_add (h.coord _)
  rw [←neg_sub, scaled_neg, norm_neg]
  exact (h.change _).trans (mul_le_mul_of_nonneg_left (Box.offset_le hm.pos ..) hp)
end Trial

namespace Probe

private lemma small (ι : Type) (T w : ℝ) :
    Tendsto (fun ε : ℝ => 3072 * dimCost ι * ε ^ (1 / 16:ℝ) * T * √w)
      (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow (by norm_num : (1 / 16:ℝ) ≠ 0)] using
    (((down.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1 / 16))).const_mul
      (3072 * dimCost ι)).mul_const T).mul_const √w


variable [ReadingComparisonResults] [Finite B] (h : OK w m J T x)
include h

private lemma converges :
    Tendsto (fun t => p.read (Trial.input t m J T x)) (trials m J)
     (𝓝 (observe p.read m J T x)) := by
  have := trials_neBot h.msg h.mark
  apply tendsto_nhds_limUnder
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro δ hδ
  obtain ⟨ε, ⟨hp, hu⟩, he⟩ := (ev.and ((small ι T w).eventually (gt_mem_nhds hδ))).exists
  refine ⟨_, image_mem_map (trials_basis.mem_of_mem (by positivity : 0 < ε / 16)), ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hb' : b.Good m J ε := Trial.Good.mono hb (by linarith)
  exact ((hb'.portrait hp.le hu).compare p h hp (by linarith) ha).trans_lt he

private lemma near [Finite B'] {L e} {n : Msg ι B' M} {s : Stage ι B'}
    (q : Portrait m J ε L e n s) (hp : 0 ≤ ε) (hu : ε ≤ 1) :
    dist (observe p.read m J T x) (p.read (s.input n (J.push L e) T x)) ≤
      3072 * dimCost ι * ε ^ (1 / 16:ℝ) * T * √w := by
  have := trials_neBot h.msg h.mark
  wlog pos : 0 < ε generalizing ε
  · obtain rfl : ε = 0 := by linarith
    simp only [Real.zero_rpow (by norm_num : (1 / 16:ℝ) ≠ 0), mul_zero, zero_mul]
    refine ge_of_tendsto (small ι T w) (ev.mono fun ε he =>
      this (q.mono he.1.le) he.1.le (he.2.trans (by norm_num)) he.1)
  refine le_of_tendsto ((p.converges h).dist tendsto_const_nhds) ?_
  exact (eventually_good (by positivity)).mono fun _ ht => q.compare p h pos hu ht

private lemma transport {L : V ι ≃ₗ[ℝ] V ι} (e : B ≃+ B')
    (hp : 0 ≤ ε) (hu : ε ≤ 1 / 2) (near : NearId m.σ L ε) :
    dist (observe p.read m J T x) (observe p.read (m.push L e) (J.push L e) T x) ≤
      3072 * dimCost ι * ε ^ (1 / 16:ℝ) * T * √w := by
  wlog pos : 0 < ε generalizing ε
  · obtain rfl : ε = 0 := by linarith
    simp only [Real.zero_rpow (by norm_num : (1 / 16:ℝ) ≠ 0), mul_zero, zero_mul]
    exact ge_of_tendsto (small ι T w) (ev.mono fun _ he =>
      this he.1.le he.2 (near.mono he.1.le) he.1)
  have : Finite B' := Finite.of_equiv B e.toEquiv
  have h' : OK w (m.push L e) (J.push L e) T x :=
    ⟨h.good, ⟨h.msg.pos, h.msg.fair⟩, h.mark.push .., h.caps⟩
  have := trials_neBot h'.msg h'.mark
  refine le_of_tendsto (tendsto_const_nhds.dist (p.converges h')) ?_
  filter_upwards [eventually_good (by positivity : 0 < ε / 16)] with b hb
  rw [Trial.input, Trial.mark, ←Mark.push_trans]
  exact
    p.near h (hb.portrait_trans hp hu near) hp (by linarith)

section
variable (n : Msg ι B M) (σ : n.σ = m.σ) (u : n.smooth = m.smooth)
include σ u

private lemma amend {c : ℝ} {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 c))
    (bound : ∀ {t ε}, 0 < ε → Trial.Good t m J ε → t.stage.Full m.σ →
      (t.amend m n).Good n J (ε + ε) →
      dist (p.read ((t.amend m n).input n J T x)) (p.read (t.input m J T x)) ≤ r ε) :
    dist (observe p.read m J T x) (observe p.read n J T x) ≤ c := by
  obtain ⟨t, lt, et⟩ := plan h.msg h.mark
  have h' : OK w n J T x :=
    ⟨h.good, ⟨σ.symm ▸ h.msg.pos, u.symm ▸ h.msg.fair⟩, h.mark, h.caps⟩
  have ea := (ev.and et).mono fun ε he => he.2.1.amend he.1.1.le h.msg σ u
  have la := tendsto_trials (by simpa using down.add down) ea
  rw [dist_comm]
  exact le_of_tendsto_of_tendsto
    (((p.converges h').comp la).dist ((p.converges h).comp lt)) hr
    (((ev.and et).and ea).mono fun ε he => bound he.1.1.1 he.1.2.1 he.1.2.2 he.2)

private lemma entropy :
    dist (observe p.read m J T x) (observe p.read n J T x) ≤
      3072 * √((unif M).entropy (fun v => n.m v - m.m v)) * T * √w := by
  refine p.amend h n σ u tendsto_const_nhds ?_
  intro t ε _ ht _ ha
  refine (p.lip ..).trans
    ((ht.valid.entropy ha.valid h.good (t.mark_valid h.mark) h.caps σ u).trans ?_)
  have := h.nonneg
  gcongr
  · norm_num
  · refine ent_le _ (fun a b eq => ?_)
    simp only [Trial.msg, Trial.amend, add_sub_cancel_left, eq]

private lemma message (tag : ∀ v, (n.m v).2 = (m.m v).2)
    {d : ℝ} (hm : (unif M).expect (fun v => ‖scaled m.σ ((n.m v).1 - (m.m v).1)‖) ≤ d) :
    dist (observe p.read m J T x) (observe p.read n J T x) ≤
      3072 * dimCost ι * d ^ (1 / 3:ℝ) * T * √w := by
  let r (ε : ℝ) := ε + (1 + ε) * d
  have hd := ((unif M).expect_nonneg (fun _ _ => norm_nonneg _)).trans hm
  have lim : Tendsto r (𝓝[>] 0) (𝓝 d) := by
    simpa using down.add ((down.const_add 1).mul_const d)
  refine p.amend h n σ u
    (((lim.rpow_const (Or.inr (by norm_num))).const_mul
      (3072 * dimCost ι) |>.mul_const T).mul_const √w)
    ?_
  intro t ε he ht hf ha
  refine (ht.valid.message ha.valid hf p h.good (t.mark_valid h.mark) h.caps h.msg.pos σ u
    (fun v => (ha.tag v).trans ((tag v).trans (ht.tag v).symm)) (h:=r ε) ?_).trans ?_
  swap
  · have := h.nonneg
    have : 0 ≤ r ε := by unfold r; positivity
    unfold dimCost
    gcongr
    norm_num
  · unfold r
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity)))
    nth_rw 1 [←(unif M).expect_const ε]
    rw [←FinLaw.expect_const_mul, ←FinLaw.expect_add]
    refine FinLaw.expect_mono _ (fun v _ => ?_)
    simp only [Trial.msg, Trial.amend, Prod.fst_add, add_sub_cancel_left]
    exact (norm_le_norm_sub_add _ (scaled m.σ (t.change (n.m v - m.m v).1))).trans
      (add_le_add (by rw [←scaled_sub]; exact ht.round_close h.msg he.le _)
        (ht.change.upper _))

end

private lemma stride {s} (hs : m.smooth = some s) (j : ℤ) (t : ℝ → Trial ι B M)
    (ht : ∀ᶠ ε in 𝓝[>] 0, (t ε).Good m J ε) :
    Tendsto (fun ε => p.read ((t ε).stage.input (((t ε).msg m).step s j) ((t ε).mark J) T x))
      (𝓝[>] 0) (𝓝 (observe p.read (m.step s j) J T x)) := by
  have h' : OK w (m.step s j) J T x := ⟨h.good, h.msg.step _ _, h.mark, h.caps⟩
  have ha := (ev.and ht).mono fun ε he => he.2.stride he.1.1.le h.msg hs j
  have hh := (p.converges h').comp
    (tendsto_trials (by simpa using down.add (down.mul_const |s.scale.step j|)) ha)
  simp only [Function.comp_def,Trial.input,Trial.mark] at hh
  simp only [Trial.stride] at hh
  exact hh

private lemma step [ThermalAPI] {s} (hs : m.smooth = some s) (i j : ℤ) :
    dist (observe p.read (m.step s i) J T x) (observe p.read (m.step s j) J T x) ≤
      speed H w s.scale * |s.scale.step (j - i)| * T * √w := by
  let v := speed H w s.scale
  let r (ε : ℝ) := v + thermalC * s.scale.d.val * ε ^ (1 / 16:ℝ)
  have lim : Tendsto r (𝓝[>] 0) (𝓝 v) := by
    simpa [r, Real.zero_rpow (by norm_num : (1 / 16:ℝ) ≠ 0)] using
      ((down.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1 / 16))).const_mul
        (thermalC * s.scale.d.val)).const_add v

  obtain ⟨t, _, ht⟩ := plan h.msg h.mark
  have l j := p.stride h hs j t (ht.mono fun _ => And.left)
  refine le_of_tendsto_of_tendsto ((l i).dist (l j))
    (((lim.mul_const _).mul_const T).mul_const _) ?_
  let := h.good.control
  let := h.good.split
  filter_upwards [ht, ev] with ε ht he
  have heq := ht.1.valid.step_read p ht.2 ((t ε).mark_valid h.mark) h.caps h.msg.pos hs
  rw [heq, heq]
  refine (p.lip ..).trans ?_
  rw [Stage.dist_fill]
  exact h.good.thermal.step_upper _ s (h.msg.fair _ hs)
    (hs ▸ ht.1.valid.supports) he.1.le (he.2.trans (by norm_num)) ht.1.box h.nonneg i j

private lemma laws [ThermalAPI] :
    RealLaws 3072 w m J T x p.read where
  converges := p.converges h
  stage hs _ hp hu hb := by simpa only [Mark.push_refl] using p.near h (hs.portrait hp hb) hp hu
  trial hp hu ht := p.near h (ht.portrait hp hu) hp (hu.trans (by norm_num))
  digit {y} hy := by
    have := trials_neBot h.msg h.mark
    have h' : OK w m J T y := {h with caps:=hy}
    refine le_of_tendsto ((p.converges h).dist (p.converges h')) ?_
    filter_upwards [eventually_good zero_lt_one] with t ht
    exact (p.lip ..).trans (ht.valid.dist_digit
      ⟨h.good, t.msg_valid h.msg, t.mark_valid h.mark, h.caps⟩ hy).le
  message n σ u tag _ hm := p.message h n σ u tag hm
  entropy n σ u := p.entropy h n σ u
  transport _ _ _ e _ hp hu near := p.transport h e hp hu near
  precision hv r := by
    let := h.good.control
    have := trials_neBot h.msg hv
    refine tendsto_nhds_unique (p.converges (h.refines r hv)) ?_
    exact ((p.converges h).mono_left (Trial.trials_refines r)).congr'
      ((Trial.input_refines r hv h.caps).mono fun _ he => congrArg p.read he.symm)
  unsmooth := by
    let n := {m with smooth := none}
    have h' : OK w n J T x :=
      ⟨h.good, ⟨h.msg.pos, by intro s hs; cases hs⟩, h.mark, h.caps⟩
    have le : trials m J ≤ trials n J := trials_basis.ge_iff.mpr fun _ he =>
      (eventually_good he).mono fun _ ht => (show Trial.Good _ n J _ from
        ⟨ht.change, ht.coord, ht.tag,
          ⟨ht.valid.covers, (by intro s hs; cases hs), ht.valid.mem⟩, ht.box⟩)
    have := trials_neBot h.msg h.mark
    refine le_of_tendsto ((p.converges h).dist ((p.converges h').mono_left le)) ?_
    exact Eventually.of_forall fun _ => (p.lip ..).trans
      ((Stage.unsmooth h.good h.nonneg).trans
        (by have := h.nonneg; gcongr; norm_num))
  step hs i j := p.step h hs i j

end Probe

public theorem realAPI [ReadingComparisonResults] [ThermalAPI] : RealAPI := by
  refine ⟨Classical.epsilon_spec ⟨3072, by norm_num, ?_⟩⟩
  intro ι B _ _ _ M D H Z _ _ _ w m J T x P h hp
  obtain ⟨p, he⟩ := hp
  rw [←he]
  exact p.laws h

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
