module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FoldBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldString
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientDigitBand

/-!
# Refolding finite ribbons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace DigitBand

variable {ι : Type}

abbrev rowsBand (n : ℕ) (B : DigitBand ι) : DigitBand (StateBlocks n × ι) :=
  B.pull Prod.snd

variable [Digit] {A : Arena} [A.Fold]

def byCopies (n : ℕ) (B : DigitBand ι) : Labels (B.rowsBand n) ≃+ (StateBlocks n → Labels B) :=
  rows _

variable (B : DigitBand ι) (j n : ℕ)

lemma fold_eq (x : A (Labels (B.rowsBand n))) :
    B.fold j n x = A.foldMany j n (run (B.byCopies n).toEquiv x) := rfl

lemma dist_fold (x y : A (Labels (B.rowsBand n))) :
    dist (B.fold j n x) (B.fold j n y) = dist x y / √2 ^ n := by
  rw [fold_eq, fold_eq, Arena.dist_foldMany, dist_run]

lemma length_fold (x : A (Labels (B.rowsBand n))) :
    A.length (B.fold j n x) = A.length x / 2 ^ n := by
  rw [fold_eq, Arena.length_foldMany, A.length_run]

lemma caps_fold [Arena.Facts] (x : A (Labels (B.rowsBand n))) (l u : ℝ) :
    Arena.Caps l u (B.fold j n x) ↔ Arena.Caps l u x := by
  rw [fold_eq, Arena.caps_foldMany, Arena.fold_caps_run]

lemma wMap_fold : WMap (B.fold (A := A) j n) :=
  (Arena.wMap_foldMany ..).comp (PreservesInterpolation.wMap_run (X := A.S) (B.byCopies n).toEquiv)

lemma Parts.fold_splice {B L H : DigitBand ι} (p : B.Parts L H)
    (x : A (Labels (L.rowsBand n))) (y : A (Labels (H.rowsBand n))) :
    B.fold j n ((p.pull Prod.snd).splice x y) = p.splice (L.fold j n x) (H.fold j n y) := by
  rw [fold_eq, fold_eq, fold_eq, splice, splice, ← Arena.foldMany_pack, ← Arena.foldMany_run,
    ← run_par]
  simp only [← run_seq]
  refine congrArg (fun e => A.foldMany j n (run e (x ⊠ y))) ?_
  exact Equiv.ext fun _ => rfl

lemma fold_pile (x : StateBlocks n → A (Labels B)) :
    B.fold j n ((B.rowsBand n).pile x) = A.foldMany j n (packPi x) := by
  rw [fold_eq, pile]
  exact congrArg (A.foldMany j n) (run_inv (X := A.S) (B.byCopies n).toEquiv.symm (packPi x))

lemma tendsto_fold_pile (x : A (Labels B)) :
    Tendsto (fun j => B.fold j n ((B.rowsBand n).pile fun _ => x)) atTop (𝓝 x) := by
  simp only [fold_pile]
  exact Arena.tendsto_foldMany_clones ..

variable [Finite ι]

lemma fold_anchor (s : ℝ) :
    B.fold j n (A.anchor _ s) = A.anchor _ s := by
  rw [fold_eq, A.run_anchor, Arena.foldMany_anchor]

lemma fold_step (t : Therm) (k : ℤ) :
    B.fold j n ((B.rowsBand n).step A t k) = B.step A t k := by
  exact ((B.cut (fun _ => k)).fold_splice j n (A.anchor _ t.l) (A.anchor _ t.u)).trans (by
    rw [fold_anchor, fold_anchor]; rfl)

lemma fold_grow (t : Therm) {B C : DigitBand ι} (h : C ≤ B)
    (x : A (Labels (C.rowsBand n))) :
    B.fold j n (grow t (pull_mono Prod.snd h) x) = grow t h (C.fold j n x) := by
  change B.fold j n (((B.cut C.lo).pull Prod.snd).splice (A.anchor _ t.l)
    (((finish h).pull Prod.snd).splice x (A.anchor _ t.u))) = _
  rw [Parts.fold_splice, Parts.fold_splice, fold_anchor, fold_anchor]
  rfl

lemma len_fold (t : Therm) (x : A (Labels (B.rowsBand n))) :
    B.len t (B.fold j n x) = (B.rowsBand n).len t x / 2 ^ n := by
  unfold len
  rw [← fold_step B j n t 0, length_fold, length_fold, sub_div]

end DigitBand

theorem AmbientSpace.FoldCapsLaw.of_prerequisites [Arena.Facts] : AmbientSpace.FoldCapsLaw where
  caps_fold B j n := B.caps_fold j n

end OAI.NumberTheory.Transcendence.PeriodBounds
