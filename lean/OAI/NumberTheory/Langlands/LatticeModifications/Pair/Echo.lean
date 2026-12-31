module

public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Tumbler

/-!
# Recast on a constant step stock

The coefficient formulas for acceleration, in the case of one base
category and one base stock, at one repeated frame. `Echo` keeps
track of some assumptions that Shelf users have already.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Recast Pocket Filter

variable {I : Type} (U : UFrame I) [Serre.Available.{0}]
    {H : Ac.{0}} [Abel H] [Tensor H] [Measured H] [TensorMeasured H]
    {T : Store.{0}}

structure Echo (W : Stock H T) where
  scale : W.F.Scales 1
  step : Stock.Step U (fun _ => W) (fun _ => scale)

variable {U} {W : Stock H T} (e : Echo U W)

namespace Echo

abbrev stock : Stock (world U H) (U.store (fun _ => T)) := e.step.stock
abbrev F : AF (world U H) (world U W.C) := e.stock.F
abbrev A : Active e.F := e.stock.A
abbrev d : Stored (U.store (fun _ => T)) e.A := e.stock.stored
abbrev coeff (U : UFrame I) (W : Stock H T) := world U W.C

end Echo

abbrev retell (U : UFrame I) (C : Ac.{0}) [Abel C] [Measured C] :
    AF (world U C) (world U (world U C)) :=
  (plan U C).sendFamily (plan U (world U C)) _ _
    (U.pass_ranked (fun _ => U.rankedDiag C) (fun _ => U.rankedDiag_scales C))

namespace Echo

def cast : Recast e.F where
  loc := retell U W.C
  ok v := (plan U (world U W.C)).ok_rep (retell U W.C (e.F v))
  push _ := IsoA.refl _

/-- Score arrow. -/
abbrev cue (X Y : world U H)
    (f : ∀ i, W.arr (X.rep i) (Y.rep i)) : Mor (e.F X) (e.F Y) :=
  (plan U W.C).map _ _ f

abbrev enc (X Y : world U H)
    (f : ∀ i, W.arr (X.rep i) (Y.rep i)) (i) :
    Mor (e.F (diagonal U (X.rep i))) (e.F (diagonal U (Y.rep i))) :=
  e.cue _ _ fun _ => f i

lemma echo (X Y : world U H) (f : ∀ i, W.arr (X.rep i) (Y.rep i)) :
    e.cast.loc.map (e.cue X Y f) =
      (plan U (world U W.C)).map (e.cast.lift X) (e.cast.lift Y) (e.enc X Y f) :=
  (plan U W.C).sendFamily_map _ _ _
    (U.pass_ranked _ (fun _ => U.rankedDiag_scales W.C)) (e.F X) (e.F Y) f

lemma map (X Y : world U H) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    e.F.map ((plan U H).map X Y f) = e.cue X Y (fun i => W.F.map (f i)) :=
  e.step.map X Y f

lemma scales : e.F.Scales 1 := e.step.scales

abbrev zone (U : UFrame I) (r : T.Region) : (U.store (fun _ => T)).Region :=
  U.cls (fun _ => r)

lemma amp (X : world U H) : Amplifiable (F := e.F) X := by
  intro v
  obtain ⟨B,hB⟩ := (plan U H).ok_rep v
  refine ⟨len _ X * B, hB.mono fun i hi => ?_⟩
  dsimp only
  rw [e.scales.len_eq,len_tObj]
  apply mul_le_mul_of_nonneg_left _ ((len _).nonneg _)
  exact ((U.rankedDiag_scales H).len_eq _).le.trans hi

variable (r : T.Region)
lemma legal [Stock.StepLaw] (b : T.Bank r) : e.cast.Legal (zone U r) where
  bank := (U.store_bank _ _).mpr (Eventually.of_forall fun _ => b)
  scale := (plan U W.C).send_scales _ _ (U.pass_ranked _ (fun _ => U.rankedDiag_scales W.C))
  natural X Y f := by
    rw [e.map,e.echo]
    suffices h : e.enc X Y (fun i => W.F.map (f i)) =
        (fun i => e.F.map (diagonalMap U (f i))) by
      rw [h]
      dsimp only [cast, IsoA.refl_hom]
      rw [Mor.seq_aid,Mor.aid_seq]
    funext i
    exact (e.map _ _ _).symm
  amp := e.amp
  full := fun {X Y} => (Stock.step U (fun _ => e.step.stock) (fun _ => e.scales)).map_surjective X Y

set_option backward.isDefEq.respectTransparency.types false in
abbrev socket : Socket W.stored r e.d (zone U r) where
  port v w f := ⟨e.cue _ _ (fun i => (f i).1),
    e.step.supports_map _ _ _ _ (Eventually.of_forall fun i => (f i).2)⟩
  aid v := forget_inj _ _ ((plan U W.C).map_aid _)
  seq _ _ _ f g := forget_inj _ _ ((plan U W.C).map_seq _ _ _ _ _).symm
  sum v w _ f := by
    apply forget_inj
    rw [AF.map_sum]
    change (∑ j, e.cue _ _ (fun i => (forget W.stored r).map (f j i))) =
      e.cue _ _ (fun i => (forget W.stored r).map (∑ j, f j i))
    simp_rw [AF.map_sum]
    exact map_sum_keys ..
  cong v w _ _ h := forget_inj _ _
    ((plan U W.C).map_congr_ae _ _ (h.mono fun _ e => congrArg _ e))

lemma surj (b : T.Bank r) (v w : world U H) :
    Function.Surjective ((e.socket r).port v w) := by
  intro f
  have ht := (U.store_bank _ _).mpr (Eventually.of_forall fun _ => b)
  obtain ⟨g,hg,h⟩ := e.step.lift _ ht _ _ f.1 f.2
  exact ⟨fun i => ⟨g i,hg i⟩,forget_inj _ _ h⟩

lemma seq (X Y Z : world U H) f g :
    e.cue X Y f ≫ₐ e.cue Y Z g = e.cue X Z (fun i => f i ≫ₐ g i) :=
  ((plan U W.C).map_seq _ _ _ _ _).symm

lemma wl (X Y Z : world U H) f :
    e.A.wl X (e.cue Y Z f) =
      e.cue _ _ (fun i => W.A.wl (X.rep i) (f i)) :=
  e.step.wl_map X Y Z f

lemma col (X v : world U H) (f : Mouths W.stored r (tUnit _) v) :
    (spool e.d (zone U r) X).col ((e.socket r).port _ _ f) =
      e.cue X (X ⊗ₒ v) (fun i => (spool W.stored r (X.rep i)).col (f i)) := by
  change e.F.map (tRUnit X).inv ≫ₐ e.A.wl X (e.cue (tUnit _) v _) = _
  erw [← (plan U H).map_tRUnit_inv,e.map,e.wl,e.seq]
  rfl

lemma play (X : world U H) (f : Socket.Yearwords (I := I) W.stored r) :
    (spool e.d (zone U r) X).play ((e.socket r).yearly f) =
      e.cue _ _ (fun i => (spool W.stored r (X.rep i)).play (f i)) := by
  change _ ≫ₐ _ ≫ₐ _ = _
  rw [← Mor.seq_assoc]
  change (spool e.d _ X).col ((e.socket r).port (tUnit (world U H)) (tUnit (world U H)) f) ≫ₐ e.F.map (tRUnit X).hom = _
  erw [e.col,← (plan U H).map_tRUnit_hom,e.map,e.seq]
  refine congrArg (e.cue X X) (funext fun i => ?_)
  exact Mor.seq_assoc ..

theorem seated : (e.socket r).Seated e.cast := by
  intro v f X
  erw [e.col,e.echo]
  dsimp only [cast,IsoA.refl_hom]
  erw [Mor.seq_aid,Mor.aid_seq]
  exact (plan U (world U W.C)).map_congr _ _ fun i => (e.col r (diagonal U (X.rep i)) (diagonal U (v.rep i)) (fun _ => f i)).symm

include e
lemma shapely [W.Sound] : Shapely W.F := by
  intro X Y h
  apply Stock.Sound.rich
  rw [e.scale.len_eq,e.scale.len_eq,h]

lemma stepShape : Shapely e.F := by
  intro X Y h
  apply Stock.Sound.rich (W := e.step.stock)
  exact (e.scales.len_eq _).trans (h.trans (e.scales.len_eq _).symm)

lemma lengths [W.Sound] : AllLengths H where
  exists_len m hm := by
    obtain ⟨X,h⟩ := Stock.Sound.avail (W := W) _ hm
    exact ⟨X,(e.scale.len_eq X).symm.trans ((W.len_eq X).trans h)⟩

lemma lengths_step : AllLengths (world U H) where
  exists_len m hm := by
    obtain ⟨X,h⟩ := Stock.Sound.avail (W := e.step.stock) _ hm
    exact ⟨X,(e.scales.len_eq X).symm.trans ((e.step.stock.len_eq X).trans h)⟩

end Echo

/-! ### Flattening -/

abbrev rerun (U : UFrame I) := U.bind fun _ => U

abbrev overlay (U : UFrame I) (C : Ac.{0}) [Abel C] [Measured C] :
    AF (world U (world U C)) (world (rerun U) C) :=
  U.rankedFlat (fun _ => U) (fun _ _ => C)

lemma retell_overlay (U : UFrame I) (C : Ac.{0}) [Abel C] [Measured C] :
    (retell U C).seq (overlay U C) = (U.bindFst (fun _ => U)).ranked (fun _ => C) := by
  refine (plan U C).fun_ext (fun _ => rfl) ?_
  intro X Y f
  refine heq_of_eq ?_
  erw [AF.seq_map,(plan U C).sendFamily_map]
  have h := U.rankedFlat_map (fun _ => U) (fun _ _ => C)
    (retell U C X) (retell U C Y) (fun i _ => f i)
  exact h.trans ((U.bindFst (fun _ => U)).ranked_map (fun _ => C) X Y f).symm

namespace Echo

lemma stripe (r : T.Region) (X : world U H) (u : I → Socket.Yearwords (I := I) W.stored r) :
    (overlay U W.C).map (e.cast.scalar e.d (zone U r)
      (fun i => (e.socket r).yearly (u i)) X) =
      (plan (rerun U) W.C).map _ _
        (fun ij => (spool W.stored r (X.rep ij.1)).play (u ij.1 ij.2)) := by
  dsimp only [scalar,cast,IsoA.refl_hom,IsoA.refl_inv]
  erw [Mor.aid_seq,Mor.seq_aid]
  refine Eq.trans ?_ (U.rankedFlat_map (fun _ => U) (fun _ _ => W.C)
    (e.cast.lift X) (e.cast.lift X)
    (fun i j => (spool W.stored r (X.rep i)).play (u i j)))
  exact congrArg _ ((plan U (world U W.C)).map_congr _ _ fun i =>
    e.play r (diagonal U (X.rep i)) (u i))

end Echo
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
