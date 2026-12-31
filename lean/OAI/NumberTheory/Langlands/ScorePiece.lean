module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FitsTuple

/-!
# Age-score coordinates for wound pieces

`scorePiece` is the version using a passive score for age. This need
not assume age nonnegative for its definition; as for `stamp`,
negative values mean zero age.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price
open Filter
open scoped _root_.Topology RankMetric

variable {G : Type} [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : ℝ}
  {R : Arith} [R.Coherent] (X Y : R.Bundle) (slot : Profile G → X.Cut)

/-- One piece from an age score. -/
def scorePiece (I : FBand L) (β : G) (A : Score Y.Cut) : (X.tensor Y).Cut :=
  (Sb.pair X.gen Y.gen).wound (fun t => slot (stamp I β t)) A

lemma rect_le_scorePiece (I : FBand L) (β : G) (A : Score Y.Cut) (t : ℝ) :
    (Sb.pair X.gen Y.gen).rect (slot (stamp I β t)) (A.ge t) ≤
      scorePiece X Y slot I β A :=
  (Sb.pair X.gen Y.gen).rect_le_wound (fun u => slot (stamp I β u)) A t

lemma monotone_scorePiece (I : FBand L) (β : G) :
    Monotone (scorePiece X Y slot I β) :=
  fun _ _ h => IndepPair.wound_mono _ le_rfl h

lemma scorePiece_sup (I : FBand L) (β : G) (A B : Score Y.Cut) :
    scorePiece X Y slot I β (A ⊔ B) =
      scorePiece X Y slot I β A ⊔ scorePiece X Y slot I β B :=
  IndepPair.wound_sup_score ..

variable [Group G] [IsTopologicalGroup G]
variable {X Y slot} {r w : ℝ} (hs : IsSlots X r w slot)

include hs

lemma scorePiece_constant (I : FBand L) (β : G) (x : ℝ) :
    scorePiece X Y slot I β (.constant x) = (Sb.pair X.gen Y.gen).left (slot (stamp I β x)) :=
  IndepPair.wound_constant_score _ (hs.mono.comp (monotone_stamp I β)) x

lemma scorePiece_le_left (I : FBand L) (β : G) {A : Score Y.Cut} {x : ℝ}
    (h : A ≤ .constant x) :
    scorePiece X Y slot I β A ≤ (Sb.pair X.gen Y.gen).left (slot (stamp I β x)) := by
  rw [← scorePiece_constant hs]
  exact monotone_scorePiece _ _ _ _ _ h

lemma scorePiece_bot (I : FBand L) (β : G) {A : Score Y.Cut} (h : A ≤ .constant 0) :
    scorePiece X Y slot I β A = ⊥ := by
  apply bot_unique
  refine (scorePiece_le_left hs I β h).trans ?_
  rw [stamp_zero, hs.slot_zero]
  simp

lemma slot_stamp_left (I : FBand L) (β : G) (t : ℝ) :
    slot (stamp I β t) = ⨆ s, ⨆ _ : s < t, slot (stamp I β s) := by
  refine le_antisymm ?_ (iSup₂_le fun s h => hs.mono (monotone_stamp I β h.le))
  apply le_of_tendsto (((hs.continuous_slot.comp (continuous_stamp I β)).tendsto t).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio t)))
  filter_upwards [self_mem_nhdsWithin] with s hs using le_iSup₂_of_le s hs le_rfl

lemma scorePiece_gt (I : FBand L) (β : G) (A : Score Y.Cut) :
    scorePiece X Y slot I β A =
      ⨆ t, (Sb.pair X.gen Y.gen).rect (slot (stamp I β t)) (A.gt t) :=
  IndepPair.wound_gt _ (x := fun t => slot (stamp I β t)) (slot_stamp_left hs I β) A

/-- Winding by an age rule equals winding by the resulting age score. -/
lemma piece_eq_scorePiece (I : FBand L) (β : G) {f : ℝ → ℝ} (hf : Monotone f)
    (M : Score2 Y.Cut) :
    piece X Y slot I β f M = scorePiece X Y slot I β (M.toScore.map f hf) := by
  rw [scorePiece_gt hs]
  simp only [piece, IndepPair.wound, Score.gt_map, IndepPair.rect_iSup]
  apply le_antisymm
  · apply iSup_le
    intro s
    rw [slot_stamp_left hs I β (f s)]
    simp only [IndepPair.iSup_rect]
    exact iSup₂_le fun t h => le_iSup_of_le t (le_iSup₂_of_le s h le_rfl)
  · exact iSup_le fun t => iSup₂_le fun s h => le_iSup_of_le s
      (IndepPair.rect_mono _ (hs.mono (monotone_stamp I β h.le)) le_rfl)

omit hs
lemma stamps_fits {I : FBand L} {a : G → ℝ} (h : (coat I a).mass ≤ w) :
    FitsTuple w (stamps I a) :=
  .of_disjoint (fun _ _ h => disjoint_stamp (.inl h))
    (by rwa [← Profile.mass_sum])

include hs in
lemma slot_coat {I : FBand L} {a : G → ℝ} (h : (coat I a).mass ≤ w) :
    slot (coat I a) = ⨆ β, slot (stamps I a β) :=
  (stamps_fits h).slot_iSup hs

variable (X Y slot)

/-- Tuple of wound pieces from age scores. -/
abbrev scorePieces (I : FBand L) (A : G → Score Y.Cut) (β : G) : (X.tensor Y).Cut :=
  scorePiece X Y slot I β (A β)

omit [Group G] [IsTopologicalGroup G] in
lemma monotone_scorePieces (I : FBand L) : Monotone (scorePieces X Y slot I) :=
  fun _ _ h β => monotone_scorePiece _ _ _ _ _ (h β)

variable {X Y slot} {I : FBand L} {a : G → ℝ}

include hs

lemma iSup_scorePieces_constant (h : (coat I a).mass ≤ w) :
    (⨆ β, scorePieces X Y slot I (fun i => .constant (a i)) β) =
      (Sb.pair X.gen Y.gen).left (slot (coat I a)) := by
  rw [slot_coat hs h, ← IndepPair.leftHom_apply, RankHom.map_iSup]
  exact iSup_congr fun β => scorePiece_constant hs I β _

omit hs in
lemma _root_.OAI.NumberTheory.Langlands.RankHom.map_indep {L M : Type*}
    [CompleteLattice L] [Ranked L] [RankCC L]
    [CompleteLattice M] [Ranked M]
    (f : RankHom L M) {ι : Type*} {x : ι → L} (hx : iSupIndep x) :
    iSupIndep (fun i => f (x i)) := by
  intro i
  have h := congrArg f (hx i).eq_bot
  rw [disjoint_iff]
  rw [map_inf f.toBoundedLatticeHom, map_bot f.toBoundedLatticeHom] at h
  simpa only [RankHom.map_iSup] using h

lemma indep_scorePieces {A : G → Score Y.Cut} (h : (coat I a).mass ≤ w)
    (hA : ∀ i, A i ≤ .constant (a i)) :
    iSupIndep (scorePieces X Y slot I A) :=
  ((Sb.pair X.gen Y.gen).leftHom.map_indep ((stamps_fits h).indep hs)).mono
    fun β => scorePiece_le_left hs _ _ (hA β)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
