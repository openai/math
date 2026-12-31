module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Brush.Bristle

/-!
# Realization on words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

lemma base_col {x} (h : x ∈ S.base d A) : x.col = S.col := by
  obtain ⟨_,_,g⟩ := mem_biUnion.mp h
  exact Brush.col_eq (Brush.paid_sub g)

lemma base_slot {x} (h : x ∈ S.base d A) : x.slot = S.col.1 :=
  congrArg Prod.fst (base_col h)

lemma base_mono (S : Scheme) (d : Draft) : Monotone (S.base d) :=
  fun _ _ => biUnion_subset_biUnion_of_subset_left _

section
variable (S d)

lemma base_union : S.base d (A ∪ B) = S.base d A ∪ S.base d B := union_biUnion

lemma base_disjoint (h : Disjoint A B) : Disjoint (S.base d A) (S.base d B) := by
  refine disjoint_left.mpr ?_
  intro x a b
  obtain ⟨t,j,g⟩ := mem_biUnion.mp a
  obtain ⟨u,k,r⟩ := mem_biUnion.mp b
  have e : t = u := Brush.token_eq (Brush.paid_sub g) (Brush.paid_sub r)
  exact disjoint_left.mp h j (e.symm ▸ k)

lemma base_cat (h : CatWords A B C) :
    CatWords (S.base d A) (S.base d B) (S.base d C) :=
  ⟨S.base_disjoint d h.disj, by rw [← h.eq, base_union]⟩

lemma dust_union : S.dust d (A ∪ B) = S.dust d A ∪ S.dust d B := union_biUnion

lemma dust_disjoint (h : Disjoint A B) : Disjoint (S.dust d A) (S.dust d B) := by
  refine disjoint_left.mpr ?_
  intro x a b
  obtain ⟨_,j,g⟩ := mem_biUnion.mp a
  obtain ⟨_,k,r⟩ := mem_biUnion.mp b
  have d {t u} (j : t ∈ A) (k : u ∈ B) : t ≠ u := fun e => disjoint_left.mp h j (e.symm ▸ k)
  refine disjoint_left.mp (Brush.fresh_grains ?_) g r
  exact d j k

lemma dust_cat (h : CatWords A B C) :
    CatWords (S.dust d A) (S.dust d B) (S.dust d C) :=
  ⟨S.dust_disjoint d h.disj, by rw [← h.eq, dust_union]⟩

lemma join (h : CatWords A B C) :
    Join (S.cell d A) (S.cell d B) (S.cell d C) :=
  ⟨S.base_cat d h,S.dust_cat d h⟩

end

lemma clean {Y} (h : Y ∈ S.dust d A) : Disjoint (S.base d B) Y := by
  obtain ⟨_,_,g⟩ := mem_biUnion.mp h
  refine disjoint_left.mpr ?_
  intro x a
  obtain ⟨_,_,k⟩ := mem_biUnion.mp a
  exact disjoint_left.mp (Brush.clean g) k

namespace Legible

variable (h : S.Legible d T)
include h

lemma brush {t} (k : t ∈ T.kit.tokens) : (S.brush (dials d) t).badges ⊆ T.badges := by
  obtain ⟨_,p,g⟩ := mem_biUnion.mp k
  exact fun _ x => mem_biUnion.mpr ⟨_,p,h.includes _ p _ g x⟩

lemma base (a : A ⊆ T.kit.tokens) : S.base d A ⊆ T.badges := by
  intro x c
  obtain ⟨_,p,g⟩ := mem_biUnion.mp c
  exact h.brush (a p) (Brush.paid_sub g)

lemma dust (a : A ⊆ T.kit.tokens) : S.dust d A ⊆ T.badges.powerset := by
  intro x c
  obtain ⟨_,p,g⟩ := mem_biUnion.mp c
  exact mem_powerset.mpr ((Brush.grains_sub g).trans (h.brush (a p)))

lemma fits (a : A ⊆ T.kit.tokens) : (S.cell d A).Fits T.badges :=
  ⟨h.base a,h.dust a,fun k => clean k⟩

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
