module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Scatter
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Light
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.BeamProof

/-!
# The entropy lower bound

For words formed by balanced readings. In a skein (thermal wire geometry).
Pairwise distances involving the bins can be computed exactly;
now use CAT(0) quadrilateral. The fixed-amplitude bound applies
to chords, hence the TangentEntropy statement.

Credits to the manuscripts and earlier developments (esp. D, Circuit).
The geometry of cuts (now via `Beam`) also adapts `D.Sampling` (similarity of computation
in `dist_sample_exact`);
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Filter _root_.Topology Compression OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Bins
open scoped Alphabet

section

variable [Digit] {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
variable {ι : Type} {m : ValuedScale ι} (B : Sites m)

private structure Pages (X : Type) [Alphabet X] (r : ℝ) where
  Range : ℕ → Type
  [alpha : ∀ b, Alphabet (Range b)]
  val : ∀ b, Str X b → Range b
  fair : ∀ b, Fair (val b)
  rate : Tendsto (fun b => width (Range b) / b) atTop (𝓝 r)

attribute [local instance] Pages.alpha

variable {r s : ℝ}

section

private def pageTail (P : Pages X r) (b : ℕ) : Type := (P.fair b).split.choose

private def cuts (P : Pages X r) : Cuts B.scale X :=
  fun i => {
    K := P.Range (B.length i)
    C := pageTail P (B.length i)
    cell_ok := (P.fair _).split.choose_spec.choose_spec.1
    chart := (P.fair _).split.choose_spec.choose
  }

private lemma key_eq (P : Pages X r) (i : ι) (x : Str X (B.length i)) :
    (cuts B P i).key x = P.val _ x :=
  (P.fair _).split.choose_spec.choose_spec.2 _

private lemma pace (P : Pages X r) : Rate (cuts B P) r := P.rate.comp B.large

end

private def long {f : X → Y} (hf : Fair f) : Pages X (shannon f) where
  Range := Str Y
  val := words f
  fair := hf.words
  rate := by
    rw [hf.shannon]
    simp only [Str, width_word]
    exact tendsto_slope _

private lemma exact_code {f : X → Y} (hf : Fair f) : Code (cuts B (long hf)) f where
  rate := pace ..
  error := tendsto_const_nhds.congr fun _ =>
    (Cut.error_zero _ (fun x y e => (key_eq _ _ _ x).symm.trans (e.trans (key_eq _ _ _ y)))).symm

variable {W : Safe m → Type*} [Wires W] [∀ X, MetricSpace (W X)] [IsometricGates W] [Nice W] (E : TemperatureCalibration W)
variable {d l t : ℝ}

/-- Heating P in the geometry. -/
private def spot (E : TemperatureCalibration W) (P : Pages X r) (d l t : ℝ) : W (B.row X) :=
  E.sample (cuts B P) d l t

private lemma long_now {f : X → Y} (hf : Fair f) (hl : d ≤ l) (ht : l ≤ t) :
    spot B E (long hf) d l t = E.read B f d l t :=
  E.canonical (exact_code B hf).recipe hl ht

private lemma strip (P : Pages X r) (Q : Pages X s)
    (h : ∀ b, Refines (P.val b) (Q.val b))
    (hl : d ≤ l) (ht : l ≤ t) :
    dist (spot B E P d l t) (spot B E Q d l t) ^ 2 =
      (B.v / 2 * (t - l) ^ 2) * (r - s) := by
  have k (i) : Refines (cuts B P i).key (cuts B Q i).key :=
    fun x y e => by
      rw [key_eq, key_eq]
      exact h _ ((key_eq B P i x).symm.trans (e.trans (key_eq B P i y)))
  rw [mul_assoc]
  exact (Beam.claim.rule E B _ _ _ _ _ _ _ _ (pace ..) (pace ..) hl ht ht).nested (.of_forall k)

private lemma crossing (P : Pages X r) (Q : Pages X s)
    (h : Tendsto (fun b => error (fun x => (P.val b x, Q.val b x))) atTop (𝓝 0))
    (hl : d ≤ l) (ht : l ≤ t) :
    dist (spot B E P d l t) (spot B E Q d l t) ^ 2 =
      (B.v / 2 * (t - l) ^ 2) * (r + s) := by
  rw [mul_assoc, mul_add ((t - l) ^ 2)]
  refine (Beam.claim.rule E B _ _ _ _ _ _ _ _ (pace ..) (pace ..) hl ht ht).independent ?_
  refine (h.comp B.large).congr fun i => ?_
  dsimp only [Function.comp_apply]
  apply congrArg error
  funext x
  exact Prod.ext (key_eq ..).symm (key_eq ..).symm

variable [∀ X, Space (W X)]
variable {f : X → Y} {g : X → Z}

private def short {a : Parts Y r} (k : Result f g r) (ha : Marginal f g a) : Pages X r where
  Range := Out r
  val := shorter f a
  fair := ha.shortFair
  rate := k.rate

private lemma gain_lower (hf : Fair f) (hg : Fair g)
    (k : Result f g r) (j : Result g f s) (hl : d ≤ l) (ht : l ≤ t) :
    (B.v / 2 * (t - l) ^ 2) * (r + s) ≤
      dist (E.read B f d l t) (E.read B g d l t) ^ 2 := by
  obtain ⟨a, ha⟩ := k.exists_marginal
  obtain ⟨b, hb⟩ := j.exists_marginal
  let A := spot B E (long hf) d l t
  let G := spot B E (long hg) d l t
  let C := spot B E (short k ha) d l t
  let D := spot B E (short j hb) d l t
  let m' := B.v / 2 * (t - l) ^ 2
  have AC : dist A C ^ 2 = m' * (shannon f - r) :=
    strip B E (long hf) (short k ha) (fun n _ _ h => congrArg (a n) h) hl ht
  have GD : dist G D ^ 2 = m' * (shannon g - s) :=
    strip B E (long hg) (short j hb) (fun n _ _ h => congrArg (b n) h) hl ht
  have CG : dist C G ^ 2 = m' * (r + shannon g) :=
    crossing B E (short k ha) (long hg) ha.good hl ht
  have DA : dist D A ^ 2 = m' * (s + shannon f) :=
    crossing B E (short j hb) (long hf) hb.good hl ht
  have CD : dist C D ^ 2 = m' * (r + s) := by
    obtain ⟨σ,sparse_f,-,both⟩ := k.pairwise _ ha
    exact crossing B E (short k ha) (short j hb) (squeeze_zero (fun _ => error_nonneg _)
      (fun n => (both n (b n) (hb.fair n)).2) sparse_f) hl ht
  have h := cross_le A G C D
  rw [cross, dist_comm A D, dist_comm G C, AC, GD, CG, DA] at h
  rw [← long_now _ _ hf hl ht, ← long_now _ _ hg hl ht]
  change m' * _ ≤ dist A G ^ 2
  linarith only [h, CD, sq_nonneg (dist A G - dist C D)]

private lemma pick (hf : Fair f) (hg : Fair g) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    Result f g (z * (unif X).CE f g) := by
  apply theoremBins hf hg
  rcases ((unif X).CE_nonneg f g).eq_or_lt with e|p
  · exact .inl (by rw [← e, mul_zero])
  · exact .inr ⟨mul_pos hz.1 p, mul_lt_of_lt_one_left p hz.2⟩

lemma entropy_read (hf : Fair f) (hg : Fair g) (hl : d ≤ l) (ht : l ≤ t) :
    (B.v / 2 * (t - l) ^ 2) * ((unif X).CE f g + (unif X).CE g f) ≤
      dist (E.read B f d l t) (E.read B g d l t) ^ 2 := by
  have ζ : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have e := ((ζ.mul_const ((unif X).CE f g)).add
    (ζ.mul_const ((unif X).CE g f))).const_mul (B.v / 2 * (t - l) ^ 2)
  rw [one_mul, one_mul] at e
  refine le_of_tendsto e ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with z hz
  exact gain_lower B E hf hg (pick hf hg hz) (pick hg hf hz) hl ht

variable [OperatorBounds] [NegligiblePermutation] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

lemma entropy_flashStat (hf : Fair f) (hg : Fair g) (hl : 0 ≤ l) (ht : l ≤ t) :
    F.unit n ^ 2 * (t - l) ^ 2 * cost f g ≤
      dist (F.flashStat n f l t) (F.flashStat n g l t) ^ 2 := by
  rw [ThermalInput.flashStat, ThermalInput.flashStat, CoreState.dist_val, ThermalInput.unit_sq]
  refine le_trans ?_ (entropy_read _ _ hf hg (F.k_mul_nonneg hl) (F.k_mono ht))
  rw [ThermalInput.sites_v, cost]
  apply le_of_eq; ring

open scoped unitInterval

lemma entropy_flashStat_tangent (hf : Fair f) (hg : Fair g) (hl : 0 ≤ l) (ht : l ≤ t) :
    F.unit n ^ 2 * (t - l) ^ 2 * cost f g ≤
      tangent (hallO _ _) (F.flashStat n f l t) (F.flashStat n g l t) ^ 2 := by
  have := time_neBot
  refine ge_of_tendsto ((limit_tangent _ _ _).pow 2) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have p0 : 0 < (p : ℝ) := hp
  rw [div_pow, le_div_iff₀ (by positivity), F.flashStat_shorten n _ hl ht,
    F.flashStat_shorten n _ hl ht]
  refine le_trans ?_ (entropy_flashStat _ _ hf hg (mul_nonneg p0.le hl)
    (mul_le_mul_of_nonneg_left ht p0.le))
  apply le_of_eq; ring

end

theorem TangentEntropy.of_prerequisites [OperatorBounds] [NegligiblePermutation] : TangentEntropy where
  lower F _ n _ _ _ hf hg hk hT := by
    rw [div_pow, le_div_iff₀ (pow_pos (uSig_pos hk _ hT) _), ThermalInput.uSig_sq F hk.le,
      mul_comm _ (Real.log _), ← mul_assoc, div_mul_cancel₀ _ (Real.log_pos hk).ne',
      mul_comm]
    simpa only [sub_zero] using entropy_flashStat_tangent F n hf hg le_rfl hT.le

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
