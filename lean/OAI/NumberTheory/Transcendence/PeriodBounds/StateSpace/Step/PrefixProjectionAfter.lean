module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ProjectionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldBand
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Hull
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings

/-!
# Exposing a warm band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace After

open Arena StateBlocks Reynolds.Fan

variable [Digit] {A : Arena} {X Y : Type}

section
variable [Facts] [AddCommGroup X] [AddCommGroup Y]

lemma through (u : ℝ) (f : A X → A Y) (s : Function.Surjective f)
    (m : ∀ x y z, dist x y ≤ dist x z → dist (f x) (f y) ≤ dist (f x) (f z))
    (h : ∀ x, Upper u (f x) ↔ Upper u x) (x : A X) :
    f (reynolds u x) = reynolds u (f x) := by
  obtain ⟨z,e⟩ := s (reynolds u (f x))
  refine (cap_projects u _).unique ((h _).mpr (cap_projects u x).mem) ?_
  rw [← e]
  exact m _ _ _ ((cap_projects u x).dist_le ((h _).mp (e.symm ▸ (cap_projects u _).mem)))

lemma parallel (u : ℝ) (e : X ≃+ Y) (x : A X) :
    run e.toEquiv (reynolds u x) = reynolds u (run e.toEquiv x) := by
  refine through _ _ (fun y => ⟨_, run_inv e.toEquiv.symm y⟩) (by simp) (fun z => ?_) x
  refine ⟨fun h => ?_, fun h => h.run _⟩
  rw [← run_inv e.toEquiv z]
  exact h.run e.symm

lemma stacked [A.Fold] [ReynoldsFact] (u : ℝ) (x : A X) (n : ℕ) :
    reynolds u (clones n x) = clones n (reynolds u x) := by
  induction n with
  | zero =>
    apply (isometry_run peelZero).injective
    erw [parallel _ (zeroAdd (X := X)), peelZero_clones, peelZero_clones]
  | succ n ih =>
    apply (isometry_run (peelPair n)).injective
    erw [parallel _ (pairAdd (X := X) n), peelPair_clones, reynolds_pack, ih, peelPair_clones]

lemma folded [A.Fold] (j : ℕ) (u : ℝ) (x : A (X × X)) :
    refold j (reynolds u x) = reynolds u (refold j x) :=
  through _ _ (refold j).surjective (fun x y z h => by
    rw [dist_refold, dist_refold]
    gcongr) (fun _ => upper_refold ..) _

end

variable [A.Fold] (j : ℕ)

def link (x : A X) : A X := refold j (x ⊠ x)

open BundleLabels in
lemma link_pack (x : A X) (y : A Y) : link j (x ⊠ y) = link j x ⊠ link j y := by
  rw [link, link, link, ← refold_pack]
  congr 1
  -- cf. D.Control.shuffle
  apply label_injective
  simp only [label_run,label_pack]
  rw [mul_mul_mul_comm]
  rfl

lemma link_run (e : X ≃ Y) (x : A X) : link j (run e x) = run e (link j x) := by
  rw [link, link, ← refold_run, run_par]

lemma link_iso : Isometry (link j : A X → _) :=
  Isometry.of_dist_eq fun x y => by
    rw [link, link, dist_refold]
    apply (sq_eq_sq₀ (by positivity) dist_nonneg).mp
    rw [div_pow, Real.sq_sqrt (by norm_num), sq_pack]
    ring

lemma link_anchor [Alphabet X] (s : ℝ) : link j (A.anchor X s) = A.anchor X s := by
  rw [link, ← A.anchor_prod, refold_anchor]

lemma link_read [Alphabet X] (t : Therm) (f : X → Y) :
    link j (reading A t f) = reading A t f := by
  have h : (A.anchorLine X).map (link_iso j) = A.anchorLine X :=
    Line.ext (link_anchor j)
  rw [reading, A.shift_def, ← Line.shift_map _ (link_iso j), h, link, refold_read _ _ t.width_nonneg]

lemma link_clones (x : A X) (n) :
    link j (clones n x) = clones n (link j x) := by
  induction n with
  | zero =>
    apply (isometry_run peelZero).injective
    rw [← link_run, peelZero_clones, peelZero_clones]
  | succ n ih =>
    apply (isometry_run (peelPair n)).injective
    rw [← link_run, peelPair_clones, peelPair_clones, link_pack, ih]

lemma fold_clones {x : A X} (h : link j x = x) (n) :
    A.foldMany j n (clones n x) = x := by
  induction n with
  | zero => rw [foldMany_zero, peelZero_clones]
  | succ n ih => rw [foldMany_succ, peelPair_clones, ← link, link_clones, h, ih]

lemma link_disk : DiskClosed {x : A X | link j x = x} := by
  -- as Spin; amp WMap as WetCenter
  have p : WMap (fun x : A X => x ⊠ x) :=
    ⟨continuous_pack.comp (continuous_id.prodMk continuous_id),
     fun u v h => PreservesInterpolation.wMap_pack.map u u v h⟩
  exact ⟨isClosed_eq (link_iso j).continuous continuous_id,
    Geoconvex.fixed (link_iso j).lipschitzWith, fun u h => ((wMap_refold j).comp p).map u u h⟩

variable [Facts] [ReynoldsFact]

lemma link_warm [AddCommGroup X] (u : ℝ) (x : A X) :
    link j (reynolds u x) = reynolds u (link j x) := by
  rw [link, ← reynolds_pack, folded]; rfl

variable {t : Therm} {ι : Type} [Finite ι]

lemma fixed_seed [A.FlagInterpolation] [WarmFacts] {b : ℕ} {v : A (innerLabels ι b)} (hv : Heats t v)
    {B : DigitBand ι} (h : (Region.dark b).all ι ≤ B) (n) :
    B.fold j n ((B.rowsBand n).pile (fun _ => warmOn t v B)) = warmOn t v B := by
  have e : link j (rawOn t v B) = rawOn t v B := by
    refine (link_disk j).hull ?_ ((rawOn_heats h).subset ⟨_,hv,rfl⟩)
    rintro _ ⟨_,_,rfl⟩; exact link_read ..
  rw [DigitBand.fold_pile]
  exact fold_clones j (by rw [warmOn, link_warm, e]) n

omit [Finite ι] in
lemma stacked_pile (u : ℝ) (B : DigitBand ι) (x : A (Labels B)) (n) :
    reynolds u ((B.rowsBand n).pile fun _ => x) =
      (B.rowsBand n).pile (fun _ => reynolds u x) := by
  have p := parallel u (B.byCopies n).symm (clones n x)
  rw [stacked] at p
  exact p.symm

end After

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
