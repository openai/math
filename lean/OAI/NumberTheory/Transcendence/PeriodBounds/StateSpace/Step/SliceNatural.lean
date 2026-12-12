module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Seam
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceBalanced
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany

/-!
# Slice naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace SliceAux

variable [Digit] [Arena.Facts] {A : Arena} {t : Therm}
variable (p : Tail) (s : t.Span)

section
variable {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]

-- Additive version; cf. tug_vary.
lemma run_probe (e : X ≃+ Y) (x : A X) :
    run e.toEquiv (probe p s x) = probe p s (run e.toEquiv x) := by
  have h (a b) : diffChart Y
      ((e.toEquiv.prodCongr e.toEquiv) ((diffChart X).symm (a,b))) =
      (e.toEquiv a,e.toEquiv b) := by
    simp [diffChart]
  cases p
  · rw [probe, Arena.lowOut, ← Arena.gradeQ_run _ _ _ _ _ h, Arena.Hush.run_prod, Arena.run_anchor]; rfl
  · rw [probe, Arena.highOut, ← Arena.gradeK_run _ _ _ _ _ h, Arena.Hush.run_prod, Arena.run_anchor]; rfl

lemma pack_probe (x : A X) (y : A Y) :
    probe p s (x ⊠ y) = probe p s x ⊠ probe p s y := by
  cases p <;> rw [probe, Arena.anchor_prod]
  · exact (ThermalShift.out_pack ..).1
  · exact (ThermalShift.out_pack ..).2
end

variable [A.FlagInterpolation] [A.Fold] [AmbientSpace.AmbientFacts] [CoreFacts] [SliceComparison]
variable {ι κ : Type}

section
variable [Finite ι] [Finite κ]

lemma error (x : StateSpace A t ι) (y : StateSpace A (u p s) ι) :
    Tendsto (fun B => dist (probe p s (x.restrict B)) (y.restrict B)) atTop (𝓝 (dist (slice p s x) y)) :=
  ((tends p s x).dist (tendsto_restrict y)).congr fun _ => AmbientSpace.dist_embed ..

variable [TensorFacts]

lemma reindex (e : ι ≃ κ) (x : StateSpace A t ι) :
    slice p s (x.reindex e) = (slice p s x).reindex e := by
  apply ext
  rw [val_reindex]
  refine tendsto_nhds_unique ((tends p s (x.reindex e)).comp tendsto_radial)
    (((AmbientSpace.wMap_reindex e).continuous.continuousAt.tendsto.comp
      ((tends p s x).comp tendsto_radial)).congr fun n => ?_)
  simp only [Function.comp_apply, scene, restrict_reindex, ← run_probe, AmbientSpace.embed_relabel]
  rfl

lemma tensor (x : StateSpace A t ι) (y : StateSpace A t κ) :
    slice p s (x.tensor y) = (slice p s x).tensor (slice p s y) := by
  apply ext
  rw [val_tensor]
  refine tendsto_nhds_unique ((tends p s (x.tensor y)).comp tendsto_radial)
    ((AmbientSpace.wMap_tensor.continuous.continuousAt.tendsto.comp
      (((tends p s x).comp tendsto_radial).prodMk_nhds
        ((tends p s y).comp tendsto_radial))).congr fun n => ?_)
  have e (B : DigitBand (ι ⊕ κ)) z w :
      probe p s (A := A) (B.stitch z w) = B.stitch (probe p s z) (probe p s w) := by
    rw [DigitBand.stitch, DigitBand.stitch, ← run_probe, pack_probe]
  simp only [Function.comp_apply, Function.uncurry, scene, restrict_tensor, e, AmbientSpace.embed_stitch]
  rfl

lemma pile (x : κ → StateSpace A t ι) :
    slice p s (pile x) = pile (fun i => slice p s (x i)) := by
  revert κ
  apply @nary_induction_fin
  · intros; exact thin.allEq ..
  intro κ _ _ i ih x
  rw [Many.pile_peel i x, Many.pile_peel i (fun j => slice p s (x j)), reindex, tensor, ih]

end

variable [Fintype ι] [DecidableEq ι] [ActionFacts]

lemma ticks (c : ι → ℤ) (x : StateSpace A t ι) :
    slice p s (x.act (tickDiag c)) = (slice p s x).act (tickDiag c) := by
  refine dist_eq_zero.mp (tendsto_nhds_unique ((error p s _ _).comp (DigitBand.tendsto_shift c)) ?_)
  simpa only [Function.comp_def, tickDiag, restrict_ticks, ← run_probe, dist_run, dist_self]
    using error p s x (slice p s x)

lemma integers (g : Matrix ι ι ℤ) (hg : IsUnit g.det) (x : StateSpace A t ι) :
    slice p s (x.act (g.map Int.cast)) = (slice p s x).act (g.map Int.cast) := by
  refine dist_eq_zero.mp (tendsto_nhds_unique ((error p s _ _).comp tendsto_radial) ?_)
  have h := (error p s x (slice p s x)).comp tendsto_radial
  rw [dist_self] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, Function.comp_apply]
  rw [radial, restrict_int hg, restrict_int hg, ← run_probe, dist_run]

lemma natural [TensorFacts] [GradeFacts] {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x : StateSpace A t ι) :
    slice p s (x.act g) = (slice p s x).act g :=
  TurnAux.commute _ (continuous_slice p s) (tensor p s) (ticks p s) (integers p s) hg x

end SliceAux

theorem SliceLaw.of_prerequisites [AmbientSpace.AmbientFacts] [Arena.Facts] [CoreFacts]
    [SliceComparison] [TensorFacts] [GradeFacts] [ActionFacts] : SliceLaw where
  sq_slice := SliceAux.sq_slice
  tendsto_sliceLow s := SliceAux.tends .low s
  localized_sliceLow s := SliceAux.locality .low s
  sliceLow_act s := SliceAux.natural .low s
  sliceLow_tensor s := SliceAux.tensor .low s
  sliceLow_reindex s := SliceAux.reindex .low s
  sliceLow_pile s := SliceAux.pile .low s
  tendsto_sliceHigh s := SliceAux.tends .high s
  localized_sliceHigh s := SliceAux.locality .high s
  sliceHigh_act s := SliceAux.natural .high s
  sliceHigh_tensor s := SliceAux.tensor .high s
  sliceHigh_reindex s := SliceAux.reindex .high s
  sliceHigh_pile s := SliceAux.pile .high s

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
