module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FoldBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldBand
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Refolding on the backdrop
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Blocks

variable [Digit] {A : Arena} [A.Fold] {t : Therm} {ι : Type} [Finite ι]

def fn (j n k : ℕ) :
    A (box (StateBlocks n × ι) k) ≃ A (box ι k) := (radial k).fold j n

omit [Finite ι] in
lemma fn_dist (j n k : ℕ) (x y : A (box (StateBlocks n × ι) k)) :
    dist (fn j n k x) (fn j n k y) = dist x y / √2 ^ n :=
  DigitBand.dist_fold (radial k) j n x y

lemma fn_base (j n k : ℕ) :
    fn j n k (zeroSeries A t (StateBlocks n × ι) k) = zeroSeries A t ι k :=
  DigitBand.fold_step (radial k) j n t 0

lemma holds_fold (j n : ℕ) {f : Series A (StateBlocks n × ι)}
    {x : AmbientSpace A t (StateBlocks n × ι)} (h : Holds f x) :
    Holds (fun k => fn j n k (f k)) (x.fold j n) := by
  change Holds _ (form _ (fun k => fn j n k (x.rep k)))
  refine (holds_form ?_).congr_dist ?_
  · obtain ⟨M,g⟩ := (holds_rep x).near
    refine ⟨M / √2 ^ n, g.mono fun k kx => ?_⟩
    beta_reduce
    rw [← fn_base j n, fn_dist]
    exact div_le_div_of_nonneg_right kx (by positivity)
  · simpa [fn_dist] using ((holds_rep x).zero h).div_const (√2 ^ n)

lemma dist_fold (j n : ℕ) (x y : AmbientSpace A t (StateBlocks n × ι)) :
    dist (x.fold j n) (y.fold j n) = dist x y / ((Real.sqrt 2) ^ n) := by
  have a := holds_rep x
  have b := holds_rep y
  exact tendsto_nhds_unique ((holds_fold j n a).dist (holds_fold j n b)) (by
    simpa only [fn_dist] using (a.dist b).div_const (√2 ^ n))

lemma fold_spread (j n : ℕ) (x : AmbientSpace A t ι) :
    (x.spread j n).fold j n = x := by
  have g : Holds (fun k => (fn j n k).symm (x.rep k)) (x.spread j n) := by
    change Holds _ (form _ (fun k => (fn j n k).symm (x.rep k)))
    apply holds_form
    obtain ⟨M,h⟩ := (holds_rep x).near
    refine ⟨M * √2 ^ n, h.mono fun k kx => ?_⟩
    beta_reduce
    rw [← div_le_iff₀ (by positivity), ← fn_dist j, fn_base, Equiv.apply_symm_apply]
    exact kx
  exact ((holds_fold j n g).congr (.of_forall fun k => (fn j n k).apply_symm_apply _)).unique
    (holds_rep x)

lemma injective_fold (j n : ℕ) : Function.Injective (fold j n : _ → AmbientSpace A t ι) := by
  intro x y h
  have := dist_fold j n x y
  rw [h, dist_self, eq_div_iff (by positivity), zero_mul] at this
  exact dist_eq_zero.mp this.symm

lemma spread_fold (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) :
    (x.fold j n).spread j n = x := by
  exact injective_fold j n (fold_spread ..)

lemma wMap_fold (j n : ℕ) : WMap (fold j n : _ → AmbientSpace A t ι) := by
  have c : Continuous (fold j n : _ → AmbientSpace A t ι) := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    simpa [dist_fold] using ((continuous_id.tendsto x).dist
      (tendsto_const_nhds (x := x))).div_const (√2 ^ n)
  exact UL.wMap (f := fun k z => fn j n k z)
    (fun k => DigitBand.wMap_fold (radial k) j n) c fun _ _ h => holds_fold j n h

lemma dist_spread (j n : ℕ) (x y : AmbientSpace A t ι) :
    dist (x.spread j n) (y.spread j n) = dist x y * √2 ^ n := by
  rw [← div_eq_iff (by positivity), ← dist_fold j, fold_spread, fold_spread]

lemma wMap_spread (j n : ℕ) : WMap (spread j n : AmbientSpace A t ι → _) := by
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    simpa [dist_spread] using ((continuous_id.tendsto x).dist
      (tendsto_const_nhds (x := x))).mul_const (√2 ^ n)
  · intro u v h
    apply injective_fold j n
    rw [fold_spread]
    exact ((wMap_fold j n).map v u (fun z => by rw [← h, fold_spread])).symm

variable [AmbientFacts] [A.FlagInterpolation]

lemma embed_fold (B : DigitBand ι) (j n : ℕ)
      (x : A (Labels (B.pull (Prod.snd (α := StateBlocks n))))) :
    embed t (B.fold j n x) = fold j n (embed t x) := by
  refine (holds_rho (embed_lives _)).unique ((holds_fold j n (holds_rho (embed_lives x))).congr ?_)
  filter_upwards [B.eventually_radial.filter_mono filt_le] with k hk
  have e : B.rowsBand n ≤ radial k := DigitBand.pull_mono Prod.snd hk
  rw [rho, rho, restrict_ge_embed e, restrict_ge_embed hk]
  exact DigitBand.fold_grow j n t hk x

lemma embed_spread (B : DigitBand ι) (j n : ℕ) (x : A (Labels B)) :
    embed t ((B.fold j n).symm x) = spread j n (embed t x) := by
  apply injective_fold j n
  rw [fold_spread, ← embed_fold, Equiv.apply_symm_apply]

lemma lives_fold_iff (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) :
    (x.fold j n).Lives ↔ x.Lives := by
  constructor
  · intro h
    rw [← spread_fold j n x]
    refine body_ambient.closed.mem_of_tendsto
      (((wMap_spread j n).continuous.tendsto _).comp (tendsto_rho h)) (.of_forall fun k => ?_)
    rw [Function.comp_apply, ← embed_spread]
    exact embed_lives _
  · intro h
    refine body_ambient.closed.mem_of_tendsto
      (((wMap_fold j n).continuous.tendsto _).comp (tendsto_rho h)) (.of_forall fun k => ?_)
    erw [Function.comp_apply, ← embed_fold (radial k) j n (x.rho k)]
    exact embed_lives _

section
variable [FoldCapsLaw]

lemma close_fold (j n : ℕ) {x : AmbientSpace A t (StateBlocks n × ι)} {a S}
    (h : x.Close a S) : (x.fold j n).Close a S := by
  intro k hk
  obtain ⟨y,c,d⟩ := h k hk
  refine ⟨_, (caps_fold (radial k) j n y ..).mpr c, ?_⟩
  erw [embed_fold, dist_fold]
  exact (div_le_self dist_nonneg (one_le_pow₀ (by norm_num))).trans d

lemma close_spread (j n : ℕ) {x : AmbientSpace A t ι} {a S} (h : x.Close a S) :
    (x.spread j n).Close (a.fan (StateBlocks n)) S := by
  intro k hk
  obtain ⟨y,c,d⟩ := h k hk
  refine ⟨((radial k).fold j n).symm y, (caps_fold (radial k) j n ..).mp (by simpa using c), ?_⟩
  erw [embed_spread (radial k) j n y, dist_spread]
  refine (mul_le_mul_of_nonneg_right d (by positivity)).trans ?_
  simp only [Bond.fee, Bond.fan, StateBlocks.sqrt_card, mul_assoc]
  exact le_of_eq (by ring)

lemma localized_fold_iff (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) :
    (x.fold j n).Localized ↔ x.Localized := by
  constructor
  · rintro ⟨a,g⟩
    rw [← spread_fold j n x]
    exact ⟨_,close_spread j n g⟩
  · exact fun ⟨_,g⟩ => ⟨_,close_fold j n g⟩

end

lemma tendsto_fold (n : ℕ) {x : AmbientSpace A t ι} (h : x.Lives) :
    Tendsto (fun j => fold j n (pile (fun _ => x))) atTop (𝓝 x) := by
  let f (x : AmbientSpace A t ι) := pile (fun _ : StateBlocks n => x)
  have c : Continuous f := continuous_pile.comp (continuous_pi fun _ => continuous_id)
  have he : Equicontinuous (fun j x => (f x).fold j n) := by
    refine fun y => Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (c.tendsto y) ε hε] with z hz j
    rw [dist_comm, dist_fold]
    exact (div_le_self dist_nonneg (one_le_pow₀ (by norm_num))).trans_lt hz
  refine closure_minimal ?_ (he.isClosed_setOfPred_tendsto continuous_id) h
  rintro y hy
  obtain ⟨B,z,rfl⟩ := Set.mem_iUnion.mp hy
  refine (((isometry_embed _).continuous.tendsto z).comp (B.tendsto_fold_pile n z)).congr
    fun j => ?_
  rw [Function.comp_apply, embed_fold, embed_pile]

end Blocks

theorem FoldBaseLaw.of_prerequisites [AmbientFacts] [FoldCapsLaw] : FoldBaseLaw where
  dist_fold := Blocks.dist_fold
  fold_spread := Blocks.fold_spread
  spread_fold := Blocks.spread_fold
  wMap_fold := Blocks.wMap_fold
  wMap_spread := Blocks.wMap_spread
  embed_fold := Blocks.embed_fold
  lives_fold_iff := Blocks.lives_fold_iff
  localized_fold_iff := Blocks.localized_fold_iff
  tendsto_fold := Blocks.tendsto_fold

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
