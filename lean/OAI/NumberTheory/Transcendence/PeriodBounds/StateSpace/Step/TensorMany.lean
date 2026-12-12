module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientTensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorRows

/-!
# Finite products on the pad

After OAI.NumberTheory.Transcendence.Schanuel.Pad.Pile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit] {A : Arena} {t : Therm} {ι κ : Type} [Finite ι]

namespace DigitBand
variable [Fintype κ] (B : DigitBand (κ × ι))

lemma step_pile (j : ℤ) : B.step A t j = B.pile (fun i => (B.block i).step A t j) := by
  rw [step, steps, ← pile_anchor, ← pile_anchor, Parts.splice_pile]
  rfl

lemma len_pile (x : (i : κ) → A (Labels (B.block i))) :
    B.len t (B.pile x) = ∑ i, (B.block i).len t (x i) := by
  unfold len
  rw [step_pile]
  simp only [pile, Arena.length_run, Arena.length_packPi, Finset.sum_sub_distrib]

end DigitBand

namespace AmbientSpace

lemma holds_empty [IsEmpty ι] (f : Series A ι) (x : AmbientSpace A t ι) : Holds f x :=
  Subsingleton.elim x.rep f ▸ holds_rep x

lemma thin [IsEmpty ι] : Subsingleton (AmbientSpace A t ι) :=
  ⟨fun x y => (holds_rep x).unique (holds_empty _ y)⟩

lemma holds_unfold [fk : Finite κ] (i : κ) (x : κ → AmbientSpace A t ι)
    (f : κ → Series A ι) (hi : Holds (f i) (x i))
    (hr : Holds (fun n => (radial n).pile (fun j => f j.1 n))
      (pile (fun j : {j // j ≠ i} => x j))) :
    Holds (fun n => (radial n).pile (fun j => f j n))
      (((x i).tensor (pile (fun j => x j.1))).reindex (DigitBand.peel ι i)) :=
  (Tensor.holds_reindex (DigitBand.peel ι i) (Tensor.holds_tensor hi hr)).congr
    (.of_forall fun n => ((radial n).pile_peel i (fun j => f j n)).symm)

lemma holds_pile [fk : Finite κ] {x : κ → AmbientSpace A t ι} {f : κ → Series A ι}
    (h : ∀ j, Holds (f j) (x j)) :
    Holds (fun n => (radial n).pile (fun j => f j n)) (pile x) := by
  induction κ, fk using nary_induction_fin with
  | empty => exact holds_empty ..
  | peel _ i ih =>
    unfold pile
    rw [(holds_unfold i x _ (holds_rep _) (ih fun _ => holds_rep _)).form]
    exact holds_unfold i x f (h i) (ih fun _ => h _)

lemma pile_peel [Finite κ] (i : κ) (x : κ → AmbientSpace A t ι) :
    pile x = ((x i).tensor (pile (fun j => x j.1))).reindex (DigitBand.peel ι i) :=
  (holds_unfold i x _ (holds_rep _) (holds_pile fun _ => holds_rep _)).form

lemma sq_pile [Fintype κ] (x y : κ → AmbientSpace A t ι) :
    dist (pile x) (pile y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  refine tendsto_nhds_unique (((holds_pile fun j => holds_rep (x j)).dist
    (holds_pile fun j => holds_rep (y j))).pow 2) ?_
  exact (tendsto_finsetSum _ (fun i _ => ((holds_rep (x i)).dist (holds_rep (y i))).pow 2)).congr
    fun n => ((radial n).sq_pile (fun j => (x j).rep n) (fun j => (y j).rep n)).symm

lemma continuous_pile [fk : Finite κ] : Continuous (pile : (κ → AmbientSpace A t ι) → _) := by
  let := Fintype.ofFinite κ
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h (i) := ((continuous_apply i).tendsto x).dist (tendsto_const_nhds (x := x i))
  simpa [← sq_pile, Real.sqrt_sq dist_nonneg] using
    (tendsto_finsetSum Finset.univ (fun i _ => (h i).pow 2)).sqrt

variable [AmbientFacts] [A.FlagInterpolation] [A.Fold]

lemma embed_pile [fk : Finite κ] (B : DigitBand (κ × ι))
    (x : (j : κ) → A (Labels (B.block j))) :
    embed t (B.pile x) = pile (fun j => embed t (x j)) := by
  induction κ, fk using nary_induction_fin with
  | empty => exact thin.elim ..
  | peel _ i ih =>
    erw [B.pile_peel i, embed_relabel, embed_stitch, ih]
    exact (pile_peel i (fun j => embed t (x j))).symm

lemma close_pile [Arena.Facts] [Finite κ] {x : κ → AmbientSpace A t ι} {a S}
    (h : ∀ j, (x j).Close a S) : (pile x).Close (a.fan κ) S := by
  let := Fintype.ofFinite κ
  intro n hn
  choose y c d using fun j => h j n hn
  refine ⟨(radial n).pile y, DigitBand.caps_pile _ t.le c, ?_⟩
  erw [embed_pile]
  exact Bond.fan_est (sq_pile ..) (fun _ => dist_nonneg) d

end AmbientSpace

namespace StateSpace

namespace Many

variable [A.FlagInterpolation] [A.Fold] [TensorLaw] [ReindexLaw]

lemma val_pile [Finite κ]
      (x : κ → StateSpace A t ι) : (pile x).val = AmbientSpace.pile (fun i => (x i).val) := by
  induction κ, ‹Finite κ› using nary_induction_fin with
  | empty => exact AmbientSpace.thin.elim ..
  | peel _ i ih =>
    apply val_ofVal
    rw [AmbientSpace.pile_peel i,
      ← ih (fun j => x j.1), ← val_tensor, ← val_reindex]
    exact mem _

lemma pile_peel [Finite κ] (i : κ) (x : κ → StateSpace A t ι) :
    pile x = ((x i).tensor (pile (fun j => x j.1))).reindex (DigitBand.peel ι i) := by
  apply ext
  rw [val_reindex, val_tensor, val_pile, val_pile]
  exact AmbientSpace.pile_peel i (fun j => (x j).val)

lemma restrict_pile [Finite κ]
      (x : κ → StateSpace A t ι) (B : DigitBand (κ × ι)) :
    (pile x).restrict B = B.pile (fun i => (x i).restrict _) := by
  induction κ, ‹Finite κ› using nary_induction_fin with
  | empty => exact Subsingleton.elim ..
  | peel _ i ih =>
    rw [pile_peel i, B.pile_peel i, restrict_reindex, restrict_tensor, ih]; rfl

lemma rho_pile [Finite κ]
      (x : κ → StateSpace A t ι) (n : ℕ) :
    (pile x).rho n = (radial n).pile (fun i => (x i).rho n) := by
  exact restrict_pile x _

lemma sq_pile [Fintype κ] (x x' : κ → StateSpace A t ι) :
    dist (pile x) (pile x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  rw [← dist_val, val_pile, val_pile, AmbientSpace.sq_pile]; rfl

lemma continuous_pile [Finite κ]
      : Continuous (pile : (κ → StateSpace A t ι) → _) := by
  apply continuous_iff_val.mpr
  simp only [val_pile]
  exact AmbientSpace.continuous_pile.comp
    (continuous_pi fun j => isometry_val.continuous.comp (continuous_apply j))

lemma tails_pile [Finite κ]
      {a : Bond} {s : Tail} {j : ℤ} {x : κ → StateSpace A t ι}
      (h : ∀ i, (x i).Tails a s j) : (pile x).Tails (a.fan κ) s j := by
  intro B i hi
  rw [restrict_pile]
  exact DigitBand.Parts.splits_pile _ fun k => h k _ i hi

section
variable [ExtLaw]

lemma chord_pile [Finite κ]
      (x x' : κ → StateSpace A t ι) (s : I) :
    chord (pile x) (pile x') s = pile (fun i => chord (x i) (x' i) s) := by
  induction κ, ‹Finite κ› using nary_induction_fin with
  | empty => exact thin.elim ..
  | peel _ i ih =>
    rw [pile_peel i, pile_peel i, pile_peel i, ← (isometry_reindex _).map_chord,
      chord_tensor, ih]

lemma wCenter_pile [Finite κ]
      (u : κ → C(Circle, StateSpace A t ι)) (w : C(Circle, StateSpace A t (κ × ι)))
      (h : ∀ z, w z = pile (fun i => u i z)) :
    wCenter w = pile (fun i => wCenter (u i)) := by
  induction κ, ‹Finite κ› using nary_induction_fin with
  | empty => exact thin.elim ..
  | peel k i ih =>
    let v : C(Circle, StateSpace A t ({j // j ≠ i} × ι)) := ⟨_,
      continuous_pile.comp (continuous_pi fun j => (u j.1).continuous)⟩
    let p : C(Circle, StateSpace A t (ι ⊕ ({j // j ≠ i} × ι))) := ⟨_,
      wMap_tensor.continuous.comp ((u i).continuous.prodMk v.continuous)⟩
    rw [pile_peel i, ← ih (fun j => u j.1) v (fun _ => rfl),
      wMap_tensor.map (u i) v p (fun _ => rfl)]
    refine ((wMap_reindex _).map p w fun z => ?_).symm
    exact ((h z).trans (pile_peel i _)).symm
end

variable [Arena.Facts] [AmbientSpace.AmbientFacts]

lemma close_pile [Finite κ]
      {a : Bond} {S : ℝ} {x : κ → StateSpace A t ι} (h : ∀ i, (x i).Close a S) :
    (pile x).Close (a.fan κ) S := by
  rw [Close, val_pile]; exact AmbientSpace.close_pile h

lemma localized_pile [Finite κ]
      {x : κ → StateSpace A t ι} (h : ∀ i, (x i).Localized) :
    (pile x).Localized := by
  obtain ⟨a,g⟩ := (eventually_all.mpr fun i => (h i).eventually).exists
  exact ⟨_,close_pile g⟩

variable [CoreFacts]

lemma length_pile [Fintype κ] {x : κ → StateSpace A t ι} (h : ∀ i, (x i).Localized) :
    (pile x).length = ∑ i, (x i).length := by
  refine tendsto_nhds_unique (tendsto_length (localized_pile h))
    ((tendsto_finsetSum _ (fun i _ => tendsto_length (h i))).congr fun n => ?_)
  rw [rho_pile]; exact ((radial n).len_pile (t := t) (fun i => (x i).rho n)).symm

end Many

omit [Digit] in
theorem PileLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [ExtLaw] [TensorLaw]
    [ReindexLaw] : PileLaw where
  val_pile := Many.val_pile
  restrict_pile := Many.restrict_pile
  rho_pile := Many.rho_pile
  sq_pile := Many.sq_pile
  continuous_pile := Many.continuous_pile
  chord_pile := Many.chord_pile
  wCenter_pile := Many.wCenter_pile
  close_pile := Many.close_pile
  localized_pile := Many.localized_pile
  length_pile := Many.length_pile
  tails_pile := Many.tails_pile

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
