module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints.ExceptionAvoidance
import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints
open OAI.NumberTheory.Transcendence.Schanuel Places Filter
open scoped Topology

variable {p : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan} {f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales p}

private lemma tail (μ : Law) {c : Place → ℝ} (cl : Light c) (cn : ∀ v, 0 ≤ c v)
    (d : ℝ) (hd : 0 < d) :
    μ.mass {σ | d * (1 + μ.mean c) < c (.arch σ)} ≤ d⁻¹ := by
  let r := d * (1 + μ.mean c)
  let s : Set Arch := {σ | r < c (.arch σ)}
  have nn := μ.nonneg cl cn
  apply le_of_mul_le_mul_left _ (show 0 < r by unfold r; positivity)
  calc
    r * μ.mass s ≤ μ.arch (fun σ => c (.arch σ)) := by
      rw [Law.mass, ← mean_const_mul]
      refine μ.arch_mono (((ArchLogBounded.const 1).indicator s).const_mul r) cl.arch fun σ => ?_
      by_cases h : σ ∈ s
      · rw [Set.indicator_of_mem h, mul_one]
        exact le_of_lt h
      · rw [Set.indicator_of_notMem h, mul_zero]
        exact cn _
    _ ≤ μ.mean c := le_add_of_nonneg_right (μ.fin_nonneg cl.fin fun _ => cn _)
    _ ≤ 1 + μ.mean c := le_add_of_nonneg_left one_pos.le
    _ = r * d⁻¹ := by rw [mul_comm]; unfold r; rw [inv_mul_cancel_left₀ hd.ne']

/-- Height control for a single light budget at each macro and cloud index. -/
public lemma AvoidsSmallExceptions.actual₂ (h : AvoidsSmallExceptions f) (c : ℕ → ℕ → Place → ℝ)
    (hc : ∀ᶠ n in p.U, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, Light (c n b) ∧ ∀ v, 0 ≤ c n b v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, c (f.n i) b (.arch (f.σ i s b)) ≤
      p.K (f.n i) ^ ε * (1 + (p.μ (f.n i)).mean (c (f.n i) b)) := by
  let bad n b := {σ | p.K n ^ ε * (1 + (p.μ n).mean (c n b)) < c n b (.arch σ)}
  refine (h bad ?_).mono fun i hi s => (hi s).mono fun b hb => le_of_not_gt hb
  intro δ hδ
  have grows := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hε).comp p.K_grows)
  filter_upwards [grows.eventually (ge_mem_nhds hδ), hc] with n hn cn
  filter_upwards [cn] with b cb
  exact (tail _ cb.1 cb.2 _ (Real.rpow_pos_of_pos (p.K_pos n) _)).trans hn

public lemma AvoidsSmallExceptions.actual (h : AvoidsSmallExceptions f) (c : ℕ → Place → ℝ)
    (hc : ∀ᶠ n in p.U, Light (c n) ∧ ∀ v, 0 ≤ c n v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, c (f.n i) (.arch (f.σ i s b)) ≤
      p.K (f.n i) ^ ε * (1 + (p.μ (f.n i)).mean (c (f.n i))) :=
  h.actual₂ (fun n _ => c n) (hc.mono fun _ hn => .of_forall fun _ => hn) ε hε

private def bill (x : ℂ) (v : Place) := max (v.log x) 0

private lemma light_bill (x : ℂ) : Light (bill x) :=
  (LogBoundedOn.log (π := id) x).max .zero

public lemma AvoidsSmallExceptions.log (h : AvoidsSmallExceptions f) (x : ℕ → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
      |Real.log ‖f.σ i s b (x (f.n i))‖| ≤ p.K (f.n i) ^ ε * (1 + (p.μ (f.n i)).h (x (f.n i))) := by
  have ord (y : ℕ → ℂ) :
      ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
        (Place.arch (f.σ i s b)).log (y (f.n i)) ≤
          p.K (f.n i) ^ ε * (1 + (p.μ (f.n i)).h (y (f.n i))) := by
    refine (h.actual (bill ∘ y)
      (.of_forall fun _ => ⟨light_bill _, fun _ => le_max_right _ _⟩) ε hε).mono ?_
    exact fun i hi s => (hi s).mono fun b hb => le_trans (le_max_left ..) hb
  filter_upwards [ord x, ord (fun n => (x n)⁻¹)] with i hi gi s
  filter_upwards [hi s, gi s] with b hb gb
  rw [Place.log_inv, Law.h_inv] at gb
  exact abs_le.mpr ⟨neg_le.mpr gb, hb⟩

/-- All entries on a prescribed archive converge to their value at a single
nominal embedding. No rate of convergence in cloud index is claimed. -/
@[expose] public def ConvergesAtEmbeddings (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales p) (s : p.P) (A : ℕ → Set ℂ)
    (σ : f.I → Arch) : Prop :=
  ∀ᶠ i in f.V, ∀ x ∈ A (f.n i), Tendsto (fun b => f.σ i s b x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (σ i x))

public lemma AvoidsSmallExceptions.nominal (h : AvoidsSmallExceptions f) {s : p.P} {A : ℕ → Set ℂ} {σ : f.I → Arch}
    (d : ConvergesAtEmbeddings f s A σ) (x : ℕ → ℂ) (hx : ∀ᶠ n in p.U, x n ∈ A n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, |Real.log ‖σ i (x (f.n i))‖| ≤
      p.K (f.n i) ^ ε * (1 + (p.μ (f.n i)).h (x (f.n i))) := by
  filter_upwards [d, f.eventually hx, h.log x ε hε] with i di xi logi
  refine le_of_tendsto ?_ (logi s)
  by_cases nz : x (f.n i) = 0
  · simp only [nz, map_zero]
    exact tendsto_const_nhds
  exact ((di _ xi).norm.log (norm_ne_zero_iff.mpr ((map_ne_zero ..).mpr nz))).abs

private lemma converges (h : AvoidsSmallExceptions f) (s : p.P) (x : ℕ → ℕ → ℂ) :
    ∀ᶠ i in f.V, ∀ j, ∃ z, Tendsto (fun b => f.σ i s b (x (f.n i) j)) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 z) := by
  let w (j : ℕ) := (1/2 : ℝ)^j
  have wp (j) : 0 < w j := by unfold w; positivity
  let a n j := w j / (1 + (p.μ n).h (x n j))
  have dp (n j) : 0 < 1 + (p.μ n).h (x n j) :=
    add_pos_of_pos_of_nonneg one_pos ((p.μ n).h_nonneg _)
  have ap (n j) : 0 < a n j := div_pos (wp j) (dp n j)
  let r n j v := a n j * bill (x n j) v
  have rn (n j v) : 0 ≤ r n j v := mul_nonneg (ap n j).le (le_max_right _ _)
  let c (n b : ℕ) v := ∑ j ∈ Finset.range b, r n j v
  have hc (n b) : Light (c n b) ∧ ∀ v, 0 ≤ c n b v :=
    ⟨LogBoundedOn.sum _ fun _ _ => (light_bill _).const_mul _, fun _ => Finset.sum_nonneg fun _ _ => rn ..⟩
  have cm (n b) : (p.μ n).mean (c n b) ≤ ∑' j, w j := by
    unfold c
    rw [mean_sum]
    refine le_trans (b := ∑ j ∈ Finset.range b, w j) (Finset.sum_le_sum fun j _ => ?_)
      (summable_geometric_two.sum_le_tsum _ fun j _ => (wp j).le)
    unfold r a
    rw [mean_const_mul, div_mul_eq_mul_div]
    exact (div_le_iff₀ (dp n j)).mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) (wp j).le)
  filter_upwards [h.actual₂ c (.of_forall fun n => .of_forall (hc n)) 1 one_pos] with i hi j
  let n := f.n i
  let C := p.K n ^ (1:ℝ) * (1 + ∑' j, w j)
  let S := OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud.map (fun b => f.σ i s b (x n j))
  refine ((isCompact_closedBall 0 (Real.exp (C / a n j))).ultrafilter_le_nhds' S ?_).imp
    fun _ hz => hz.2
  change ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, f.σ i s b (x n j) ∈ _
  filter_upwards [hi s, (eventually_gt_atTop j).filter_mono OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud_le] with b hb jb
  rw [Metric.mem_closedBall, dist_zero_right]
  let v := Place.arch (f.σ i s b)
  refine (v.abv_le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
  refine (le_max_left _ 0).trans ((le_div_iff₀' (ap n j)).mpr ?_)
  have le : r n j v ≤ c n b v :=
    Finset.single_le_sum (fun t _ => rn n t v) (Finset.mem_range.mpr jb)
  exact (le.trans hb).trans (mul_le_mul_of_nonneg_left
    (by gcongr; exact cm n b) (Real.rpow_nonneg (p.K_pos _).le _))

open Cardinal in
private lemma extend (F : IntermediateField ℚ ℂ) [Countable F] (σ : ℕ → Arch)
    (h : ∀ x : F, ∃ z, Tendsto (fun b => σ b x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 z)) :
    ∃ τ : Arch, ∀ x : F, Tendsto (fun b => σ b x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (τ x)) := by
  choose g hg using h
  let G : F →+* ℂ :=
    { toFun := g
      map_one' := tendsto_nhds_unique (hg 1) (by simp)
      map_zero' := tendsto_nhds_unique (hg 0) (by simp)
      map_add' x y := tendsto_nhds_unique (hg _) (by simpa using (hg x).add (hg y))
      map_mul' x y := tendsto_nhds_unique (hg _) (by simpa using (hg x).mul (hg y)) }
  have h1 : Algebra.trdeg ℚ F ≤ ℵ₀ := by
    obtain ⟨_,h⟩ := exists_isTranscendenceBasis ℚ F
    rw [← h.cardinalMk_eq_trdeg]
    exact mk_le_aleph0
  have h2 : ℵ₀ < Algebra.trdeg ℚ ℂ := by
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    obtain ⟨_,h⟩ := exists_isTranscendenceBasis ℚ ℂ
    rw [← h.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h
        (by simp) aleph0_lt_mk]
    exact aleph0_lt_mk
  obtain ⟨τ,H⟩ := Fields.exists_extend G.toRatAlgHom (.inr (h1.trans_lt h2))
  refine ⟨τ, fun x => ?_⟩
  rw [H]
  exact hg x

open IntermediateField

open Cardinal in
/-- ComplexPoints embeddings on a prescribed countable archive. -/
public lemma AvoidsSmallExceptions.limit (h : AvoidsSmallExceptions f) (s : p.P) (A : ℕ → Set ℂ) (hA : ∀ n, (A n).Countable) :
    ∃ σ, ConvergesAtEmbeddings f s A σ := by
  let F n := adjoin ℚ (A n)
  have ct (n) : Countable (F n) := by
    have := (hA n).to_subtype
    refine mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le ..).trans ?_)
    exact max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl
  choose x hx using fun n => exists_surjective_nat (F n)
  suffices ∀ᶠ i in f.V, ∃ σ : Arch, ∀ y ∈ A (f.n i),
      Tendsto (fun b => f.σ i s b y) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (σ y)) from this.choice
  filter_upwards [converges h s (fun n j => x n j)] with i hi
  obtain ⟨τ,hτ⟩ := extend (F (f.n i)) (f.σ i s) (fun y => by
    obtain ⟨j,rfl⟩ := hx _ y
    exact hi j)
  exact ⟨τ, fun y hy => hτ ⟨y, subset_adjoin _ _ hy⟩⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints
