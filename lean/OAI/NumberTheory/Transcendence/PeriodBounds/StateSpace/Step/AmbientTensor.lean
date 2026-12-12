module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientDigitBand

/-!
# AmbientSpace tensor and reindex

After Schanuel.Microstates.Tensor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Tensor

variable [Digit] {A : Arena} {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

lemma holds_reindex (e : ι ≃ κ) {x : AmbientSpace A t ι} {f : Series A ι} (h : Holds f x) :
    Holds (fun n => run ((radial n).relabel e).toEquiv (f n)) (x.reindex e) := by
  unfold reindex
  refine (holds_form ?_).congr_dist ?_
  · obtain ⟨M,g⟩ := (holds_rep x).near
    refine ⟨M,g.mono fun n b => ?_⟩
    beta_reduce
    erw [zeroSeries, DigitBand.step_relabel e, dist_run]
    exact b
  · exact ((holds_rep x).zero h).congr fun n => by erw [dist_run]; rfl

lemma isometry_reindex (e : ι ≃ κ) : Isometry (reindex e : AmbientSpace A t ι → _) := by
  exact Isometry.of_dist_eq fun x y => tendsto_nhds_unique
    ((holds_reindex e (holds_rep x)).dist (holds_reindex e (holds_rep y))) (by
      exact ((holds_rep x).dist (holds_rep y)).congr fun n =>
        by erw [dist_run]; rfl)

lemma wMap_reindex (e : ι ≃ κ) : WMap (reindex e : AmbientSpace A t ι → _) := by
  let f (n) : A (box ι n) → A (box κ n) := run ((radial n).relabel e).toEquiv
  exact UL.wMap (f := f) (fun _ => PreservesInterpolation.wMap_run _)
    (isometry_reindex e).continuous fun _ _ h => holds_reindex e h

lemma holds_tensor {x : AmbientSpace A t ι} {f : Series A ι} (h : Holds f x)
    {y : AmbientSpace A t κ} {g : Series A κ} (k : Holds g y) :
    Holds (fun n => (radial n).stitch (f n) (g n)) (x.tensor y) := by
  unfold tensor
  refine (holds_form ?_).congr_dist ?_
  · obtain ⟨M,a⟩ := (holds_rep x).near
    obtain ⟨N,b⟩ := (holds_rep y).near
    refine ⟨M+N,?_⟩
    filter_upwards [a,b] with n h₁ h₂
    rw [zeroSeries, DigitBand.step_stitch]
    exact (DigitBand.dist_stitch ..).trans (add_le_add h₁ h₂)
  · refine squeeze_zero (fun _ => dist_nonneg) (fun _ => DigitBand.dist_stitch ..) ?_
    simpa only [add_zero] using! ((holds_rep x).zero h).add ((holds_rep y).zero k)

lemma sq_tensor (x x' : AmbientSpace A t ι) (y y' : AmbientSpace A t κ) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  exact tendsto_nhds_unique
    (((holds_tensor (holds_rep x) (holds_rep y)).dist
      (holds_tensor (holds_rep x') (holds_rep y'))).pow 2) (by
        exact ((((holds_rep x).dist (holds_rep x')).pow 2).add
          (((holds_rep y).dist (holds_rep y')).pow 2)).congr fun n => by erw [DigitBand.sq_stitch]; rfl)

lemma wMap_tensor : WMap₂ (tensor : AmbientSpace A t ι → AmbientSpace A t κ → _) := by
  have hc : Continuous (Function.uncurry
      (tensor : AmbientSpace A t ι → AmbientSpace A t κ → _)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have h := (continuous_fst.tendsto z).dist (tendsto_const_nhds (x := z.1))
    have k := (continuous_snd.tendsto z).dist (tendsto_const_nhds (x := z.2))
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have w := ((h.pow 2).add (k.pow 2)).sqrt
    simpa [← sq_tensor, Real.sqrt_sq dist_nonneg] using! w
  exact UL.wMap₂ (f := fun n a b => (radial n).stitch a b) (fun n => DigitBand.wMap_stitch _) hc
    fun _ _ _ _ h k => holds_tensor h k

variable [AmbientLaw] [A.FlagInterpolation] [A.Fold]

lemma embed_relabel (e : ι ≃ κ) (B : DigitBand κ) (x : A (Labels (B.pull e))) :
    embed t (run (B.relabel e).toEquiv x) = (embed t x).reindex e := by
  refine (holds_rho (embed_lives _)).unique
    ((holds_reindex e (holds_rho (embed_lives x))).congr ?_)
  filter_upwards [B.eventually_radial.filter_mono filt_le] with n hn
  have h : B.pull e ≤ radial n := DigitBand.pull_mono e hn
  rw [rho, rho, restrict_ge_embed hn, restrict_ge_embed h, DigitBand.grow_relabel]
  rfl

lemma embed_stitch (B : DigitBand (ι ⊕ κ))
      (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    embed t (B.stitch x y) = (embed t x).tensor (embed t y) := by
  refine (holds_rho (embed_lives _)).unique
    ((holds_tensor (holds_rho (embed_lives x)) (holds_rho (embed_lives y))).congr ?_)
  filter_upwards [B.eventually_radial.filter_mono filt_le] with n hn
  have l : B.pull Sum.inl ≤ radial n := DigitBand.pull_mono _ hn
  have r : B.pull Sum.inr ≤ radial n := DigitBand.pull_mono _ hn
  rw [rho, rho, rho, restrict_ge_embed hn, restrict_ge_embed l,
    restrict_ge_embed r, DigitBand.grow_stitch]
  rfl

lemma tendsto_reindex (e : ι ≃ κ) {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun n => embed t (run ((radial n).relabel e).toEquiv (x.rho n))) atTop
      (𝓝 (x.reindex e)) :=
  ((isometry_reindex e).continuous.tendsto x |>.comp (tendsto_rho hx)).congr
    fun _ => (embed_relabel ..).symm

lemma tendsto_tensor {x : AmbientSpace A t ι} {y : AmbientSpace A t κ} (hx : x.Lives) (hy : y.Lives) :
    Tendsto (fun n => embed t ((radial n).stitch (x.rho n) (y.rho n))) atTop
      (𝓝 (x.tensor y)) :=
  ((wMap_tensor.continuous.tendsto (x,y)).comp
    ((tendsto_rho hx).prodMk_nhds (tendsto_rho hy))).congr fun _ => (embed_stitch ..).symm

lemma reindex_lives (e : ι ≃ κ) {x : AmbientSpace A t ι} (hx : x.Lives) : (x.reindex e).Lives := by
  exact body_ambient.closed.mem_of_tendsto (tendsto_reindex e hx)
    (.of_forall fun _ => embed_lives _)

lemma tensor_lives {x : AmbientSpace A t ι} {y : AmbientSpace A t κ} (hx : x.Lives) (hy : y.Lives) :
    (x.tensor y).Lives := by
  exact body_ambient.closed.mem_of_tendsto (tendsto_tensor hx hy)
    (.of_forall fun _ => embed_lives _)

lemma probe (B : DigitBand ι) {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun n => (embed t (x.rho n)).restrict B) atTop (𝓝 (x.restrict B)) :=
  restrict_lim B hx (tendsto_rho hx) (.of_forall fun _ => embed_lives _)

section
variable [Arena.Facts]

lemma testReindex (e : ι ≃ κ) {B C : DigitBand κ} (k : C ≤ B)
    (x : A (Labels (B.pull e))) :
    run (C.relabel e).toEquiv ((embed t x).restrict _) =
      (embed t (run (B.relabel e).toEquiv x)).restrict C := by
  rw [restrict_le_embed k, DigitBand.crop_relabel, restrict_le_embed (DigitBand.pull_mono _ k)]

lemma restrict_reindex (e : ι ≃ κ) {x : AmbientSpace A t ι} (hx : x.Lives) (B : DigitBand κ) :
    (x.reindex e).restrict B = run (B.relabel e).toEquiv (x.restrict (B.pull e)) := by
  refine tendsto_nhds_unique (restrict_lim B (reindex_lives e hx) (tendsto_reindex e hx)
    (.of_forall fun _ => embed_lives _)) ?_
  refine (((isometry_run _).continuous.tendsto _).comp (probe _ hx)).congr' ?_
  filter_upwards [B.eventually_radial] with n hn
  exact testReindex e hn _

end

variable [DigitBand.CropFacts]

lemma testTensor {B C : DigitBand (ι ⊕ κ)} (k : C ≤ B)
    (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    C.stitch ((embed t x).restrict _) ((embed t y).restrict _) =
      (embed t (B.stitch x y)).restrict C := by
  rw [restrict_le_embed k, DigitBand.crop_stitch k (DigitBand.pull_mono _ k) (DigitBand.pull_mono _ k),
    restrict_le_embed (DigitBand.pull_mono Sum.inl k), restrict_le_embed (DigitBand.pull_mono Sum.inr k)]

lemma restrict_tensor {x : AmbientSpace A t ι} {y : AmbientSpace A t κ} (hx : x.Lives) (hy : y.Lives)
      (B : DigitBand (ι ⊕ κ)) :
    (x.tensor y).restrict B = B.stitch (x.restrict _) (y.restrict _) := by
  refine tendsto_nhds_unique (restrict_lim B (tensor_lives hx hy) (tendsto_tensor hx hy)
    (.of_forall fun _ => embed_lives _)) ?_
  refine ((B.wMap_stitch.continuous.tendsto (_,_)).comp
    ((probe _ hx).prodMk_nhds (probe _ hy))).congr' ?_
  filter_upwards [B.eventually_radial] with n hn
  exact testTensor hn _ _

end Tensor

theorem TensorLaw.of_prerequisites [Arena.Facts] [DigitBand.CropFacts] [AmbientLaw] : TensorLaw where
  wMap_tensor := Tensor.wMap_tensor
  sq_tensor := Tensor.sq_tensor
  tensor_lives := Tensor.tensor_lives
  restrict_tensor := Tensor.restrict_tensor
  embed_stitch := Tensor.embed_stitch
  isometry_reindex := Tensor.isometry_reindex
  wMap_reindex := Tensor.wMap_reindex
  reindex_lives := Tensor.reindex_lives
  restrict_reindex := Tensor.restrict_reindex
  embed_relabel := Tensor.embed_relabel

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
