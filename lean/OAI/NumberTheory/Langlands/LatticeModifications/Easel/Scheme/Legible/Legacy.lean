module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Stretch

/-!
# Comparison on old-tone decks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

namespace Legible

variable (h : S.Legible d T) (o : ∀ p ∈ T, S.tone p.name = .old)
variable {x : Token}

include o in
lemma old (a : x ∈ T.kit.tokens) : S.tone x.addr.lane = .old := by
  obtain ⟨_,j,r⟩ := Tray.tokens_iff.mp a
  rw [r.name]
  exact o _ j

include h o

lemma tag_old (a : x ∈ T.kit.tokens) : S.tag d x = x.markBadge := by
  unfold Scheme.tag
  split
  · rename_i e
    simp [Token.markBadge,e,Token.mainMark,h.mark a e,h.n a,Brush.plus,
      Scheme.brush,dials,old o a]
  · rfl

lemma paid_old (a : x ∈ T.kit.tokens) : (S.brush (dials d) x).paid = x.base d := by
  rw [Brush.paid]
  cases e : x.kind with
  | step =>
    simp [Brush.plus,Scheme.brush,e,Token.base,old o a,h.n a,h.step a e,Dials.step,dials]
  | mark =>
    simp [Brush.plus,Scheme.brush,e,Token.base,Token.markBadge,Token.mainMark,old o a,h.n a,
      h.mark a e,dials]
  | dust =>
    simp [Brush.plus,Scheme.brush,e,Token.base,old o a,h.dust_shape a e,face,oldDust]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma grains_old (a : x ∈ T.kit.tokens) : (S.brush (dials d) x).grains = x.grains d := by
  rw [Brush.grains]
  cases e : x.kind with
  | step | mark => simp [Scheme.brush,e,Token.grains]
  | dust =>
    unfold Brush.grain
    simp [Brush.minus,Scheme.brush,e,Token.grains,old o a,h.dust_shape a e,
      face,oldDust,dials,Draft.grain]

lemma factor_old (r : RateCard) (a : x ∈ T.kit.tokens) :
    (S.scale d r).factor x = r.scale.factor x :=
  congrArg r.rate (h.tag_old o a)

lemma base_old (a : A ⊆ T.kit.tokens) : T.base A = S.base d A := by
  refine biUnion_congr rfl ?_
  intro x m
  rw [h.draft _ (h.names.listed (a m)).1,h.paid_old o (a m)]

lemma dust_old (a : A ⊆ T.kit.tokens) : T.dust A = S.dust d A := by
  refine biUnion_congr rfl ?_
  intro x m
  rw [h.draft _ (h.names.listed (a m)).1,h.grains_old o (a m)]

lemma cell_old (a : A ⊆ T.kit.tokens) : T.cell A = S.cell d A := by
  rw [Tray.cell,h.base_old o a,h.dust_old o a]
  rfl

lemma agrees {N : Ac.{0}} [Tensor N] (w : Weave N Badge) :
    Book.Agrees T.kit.tokens (T.weaveBook w) (S.book d w) where
  obj a := congrArg w.v (h.cell_old o a)
  unit := by
    have b : Book.Agrees T.kit.tokens
        (T.colBook w.b w.r.book) (S.colBook d w.b w.r.book) :=
      (((.refl .. : Book.Agrees _ w.b _).pull h.names.takes_base (fun _ => h.base_old o)).tensor
        ((.refl .. : Book.Agrees _ w.r.book _).pull h.names.takes_dust
          (fun _ => h.dust_old o))).copies (fun _ => h.dust_old o)
    have r : ArrowEq (w.retract (T.cell ∅)) (w.retract (S.cell d ∅)) := by
      rw [h.cell_old o (empty_subset _)]; exact .rfl
    exact b.unit.seq r
  mul p c := by
    simp only [Tray.weaveBook,Scheme.book]
    rw [h.cell_old o c,h.cell_old o (p.left.trans c),
      h.cell_old o (p.right.trans c)]
    exact .rfl

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
