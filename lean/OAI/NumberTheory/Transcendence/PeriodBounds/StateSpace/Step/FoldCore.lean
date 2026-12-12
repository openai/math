module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreLength
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FoldBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldBand

/-!
# Block operations on the pad
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Blocks

variable [CoreFacts] [AmbientSpace.FoldBaseFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma val_fold (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) :
    (x.fold j n).val = x.val.fold j n := by
  exact val_map ((AmbientSpace.wMap_fold j n).continuous.comp isometry_val.continuous)
    (fun _ => (AmbientSpace.localized_fold_iff ..).mpr) x

lemma val_spread (j n : ℕ) (x : StateSpace A t ι) :
    (x.spread j n).val = x.val.spread j n := by
  refine val_map ((AmbientSpace.wMap_spread j n).continuous.comp isometry_val.continuous)
    (fun y hy => (AmbientSpace.localized_fold_iff j n _).mp ?_) x
  rw [Function.comp_apply, AmbientSpace.fold_spread]; exact hy

lemma dist_fold (j n : ℕ) (x y : StateSpace A t (StateBlocks n × ι)) :
    dist (x.fold j n) (y.fold j n) = dist x y / ((Real.sqrt 2) ^ n) := by
  rw [← dist_val, val_fold, val_fold, AmbientSpace.dist_fold, dist_val]

lemma fold_spread (j n : ℕ) (x : StateSpace A t ι) :
    (x.spread j n).fold j n = x := by
  exact ext (by rw [val_fold, val_spread, AmbientSpace.fold_spread])

lemma spread_fold (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) :
    (x.fold j n).spread j n = x := by
  exact ext (by rw [val_spread, val_fold, AmbientSpace.spread_fold])

lemma localized_fold_iff (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) :
    (x.fold j n).Localized ↔ x.Localized := by
  change (x.fold j n).val.Localized ↔ x.val.Localized
  rw [val_fold, AmbientSpace.localized_fold_iff]

lemma wMap_fold (j n : ℕ) : WMap (fold j n : _ → StateSpace A t ι) := by
  apply wMap_of_val
  rw [show val ∘ (fold j n : _ → StateSpace A t ι) = AmbientSpace.fold j n ∘ val
    from funext (val_fold j n)]
  exact (AmbientSpace.wMap_fold j n).comp wMap_val

lemma wMap_spread (j n : ℕ) : WMap (spread j n : StateSpace A t ι → _) := by
  apply wMap_of_val
  rw [show val ∘ (spread j n : StateSpace A t ι → _) = AmbientSpace.spread j n ∘ val
    from funext (val_spread j n)]
  exact (AmbientSpace.wMap_spread j n).comp wMap_val

lemma length_fold (j n : ℕ) {x : StateSpace A t (StateBlocks n × ι)} (h : x.Localized) :
    (x.fold j n).length = x.length / 2 ^ n := by
  let f (k : ℕ) := (radial k).fold j n (x.rho k)
  apply tendsto_nhds_unique (f := fun k => (radial k).len t (f k)) (l := atTop)
  · have g := (localized_fold_iff j n x).mpr h
    obtain ⟨a,h⟩ := h
    refine tendsto_length_of_approx g (a+a) ?_
    filter_upwards [a.ready_eventually 1] with k hk
    rw [val_fold]
    erw [AmbientSpace.embed_fold (radial k) j n (x.rho k)]
    rw [AmbientSpace.dist_fold]
    exact (div_le_self dist_nonneg (one_le_pow₀ (by norm_num))).trans
      ((close_dist h hk le_rfl).trans (by rw [two_mul]; exact Bond.fee_add ..))
  · exact ((tendsto_length h).div_const (2 ^ n)).congr fun k =>
      ((radial k).len_fold j n t (x.rho k)).symm

variable [TensorFacts]

lemma tendsto_fold_power (n : ℕ) (x : StateSpace A t ι) :
    Tendsto (fun j => fold j n (x.power (StateBlocks n))) atTop (𝓝 x) := by
  apply isometry_val.isEmbedding.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, val_fold, power, val_pile] using AmbientSpace.tendsto_fold n (lives x)

end Blocks

theorem FoldLaw.of_prerequisites [CoreFacts] [AmbientSpace.FoldBaseFacts] [TensorFacts] : FoldLaw where
  dist_fold := Blocks.dist_fold
  fold_spread := Blocks.fold_spread
  spread_fold := Blocks.spread_fold
  val_fold := Blocks.val_fold
  wMap_fold := Blocks.wMap_fold
  wMap_spread := Blocks.wMap_spread
  localized_fold_iff := Blocks.localized_fold_iff
  length_fold := Blocks.length_fold
  tendsto_fold_power := Blocks.tendsto_fold_power

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
