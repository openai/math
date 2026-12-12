module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropFit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Body

/-!
# Swap and tube tests via saturation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace BandLemmas

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
open StateCross

lemma body_splits {B L H : DigitBand ι} (p : B.Parts L H) (s : Tail) {δ : ℝ} (h : 0 ≤ δ) :
    StateHull {x : A (Labels B) | p.Splits t s x δ} := by
  cases s
  · simpa [Parts.Splits, Parts.SplitsLow] using
      (StateHull.range (p.isometry_left (A.anchor _ t.l))
        (wMap_left p.wMap_splice _)).tube h
  · simpa [Parts.Splits, Parts.SplitsHigh] using
      (StateHull.range (p.isometry_right (A.anchor _ t.u))
        (wMap_right p.wMap_splice _)).tube h

variable [A.Fold]

lemma along_chart {X U V : Type} [Alphabet V]
    (c : X ≃ U × V) (x : A X) (s : ℝ)
    (e : Equiv.Perm (X × V)) (f g : Equiv.Perm V)
    (he : ∀ a b z, e (c.symm (a,b), z) = (c.symm (a,g z), f b)) :
    ∃ y, dist x (run c.symm (y ⊠ A.anchor V s)) ≤
      dist (run e (x ⊠ A.anchor V s)) (x ⊠ A.anchor V s) := by
  obtain ⟨y, hy⟩ := Saturated.split (A := U) (run c x) (A.anchor V s)
  refine ⟨y, ?_⟩
  let d : X ⇝ (U ◇ V) := c
  let f' : V ⇝ V := f.symm
  let g' : V ⇝ V := g
  let e' : (X ◇ V) ⇝ (X ◇ V) := e
  change dist _ (run (invG d) _) ≤ dist (run e' _) _
  rw [← dist_run d, run_inv', dist_comm (run e' _), ← dist_run (d ⨷ f')]
  have q : (e' ⨟ d ⨷ f') =
      ((d ⨷ g') ⨟ (assocG ⨟ (idG ⨷ swapG) ⨟ invG assocG)) := by
    apply Equiv.ext
    rintro ⟨a,z⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := c.symm.surjective a
    change (c (e _).1, f.symm (e _).2) =
      (((c (c.symm (a,b))).1, g z), (c (c.symm (a,b))).2)
    simp [he]
  rw [run_par, ← run_seq, q, run_seq, run_par, A.run_anchor, A.run_anchor]
  exact hy

lemma splitHigh_swap {B L H : DigitBand ι} (p : B.Parts L H) (x : A (Labels B))
      (e : Equiv.Perm (Labels B × Labels H)) (f g : Equiv.Perm (Labels H))
      (he : ∀ a b z, e (p.split.symm (a,b), z) = (p.split.symm (a,g z), f b)) :
    p.SplitsHigh t x (dist (run e (x ⊠ A.anchor _ t.u)) (x ⊠ A.anchor _ t.u)) := by
  exact along_chart p.split x t.u e f g he

lemma splitLow_swap {B L H : DigitBand ι} (p : B.Parts L H) (x : A (Labels B))
      (e : Equiv.Perm (Labels B × Labels L)) (f g : Equiv.Perm (Labels L))
      (he : ∀ a b z, e (p.split.symm (a,b), z) = (p.split.symm (g z,b), f a)) :
    p.SplitsLow t x (dist (run e (x ⊠ A.anchor _ t.l)) (x ⊠ A.anchor _ t.l)) := by
  obtain ⟨y, hy⟩ := along_chart (p.split.trans (Equiv.prodComm ..)) x t.l e f g
    (fun _ _ _ => he ..)
  let d : (Labels L ◇ Labels H) ⇝ Labels B := p.split.symm
  change dist _ (run (swapG ⨟ d) _) ≤ _ at hy
  rw [run_seq, run_swap] at hy
  exact ⟨y, hy⟩

end BandLemmas

theorem TailLaw.of_prerequisites [Arena.Facts] : TailLaw where
  splitLow_swap := BandLemmas.splitLow_swap
  splitLow_grade := BandLemmas.splitLow_grade
  splits_gradeQ := BandLemmas.splits_gradeQ
  splitHigh_swap := BandLemmas.splitHigh_swap
  splitHigh_grade := BandLemmas.splitHigh_grade
  splits_gradeK := BandLemmas.splits_gradeK
  splits_crop := BandLemmas.splits_crop
  split_crop := BandLemmas.split_crop
  body_splits := BandLemmas.body_splits
  dist_grow_crop := BandLemmas.dist_grow_crop
  splitsLow_grow := BandLemmas.splitsLow_grow
  splitsLow_weaken := BandLemmas.splitsLow_weaken
  splitsHigh_grow := BandLemmas.splitsHigh_grow
  splitsHigh_weaken := BandLemmas.splitsHigh_weaken

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
