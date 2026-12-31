module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Reel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Patch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# A cheap binary system gives a reel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
variable {R : Arith} {X : R.Bundle}

/-- Cell quotients. -/
structure Slices (G : Type) (X : R.Bundle) where
  Y (e : Set G) : R.Bundle
  r (e : Set G) : Mor X.obj (Y e).obj

namespace Slices

open MeasureTheory.Langlands

variable (a : Slices G X)

abbrev g (e) := X.map (a.Y e) (a.r e)

abbrev chop (e) := bip.lift (a.r e) (a.r eᶜ)
abbrev cut (e) := bip.lift (a.g e) (a.g eᶜ)

/-- Laws: complementary, ordered, equidistributed. -/
structure Valid : Prop where
  both {e} (h : Thin e) : (a.cut e).IsIso
  nested {e d} (h : Thin e) (k : Thin d) (u : d ⊆ e) :
    ∃ f, a.g e ≫ₐ f = a.g d
  rank {e} (h : Thin e) :
    (a.Y e).rank = (haarProb G).real e * X.rank

def Affordable : Prop :=
  ∀ (q : LieQuotient G) (M : ThinMesh q.G),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      ∑ i, max (a.Y (q.proj ⁻¹' M.cell n i)).deg 0 ≤ K * (n+1)
open Classical in
def back (e) := if h : (a.cut e).IsIso then bip.inl ≫ₐ h.iso.inv else 0

def filter (e) := a.g e ≫ₐ a.back e

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
lemma g_rat (e) : X.Rat (a.Y e) (a.g e) := X.rat_map _ _

namespace Valid
variable {a} (h : a.Valid) {e d : Set G}
include h
omit [T2Space G]

lemma back_cut (t : Thin e) : a.back e ≫ₐ a.cut e = bip.inl := by
  rw [back,dite_eq_left (h.both t),Mor.seq_assoc,show (h.both t).iso.inv ≫ₐ a.cut e = aid _ from (h.both t).iso.inv_hom,Mor.seq_aid]

lemma back_g (t : Thin e) : a.back e ≫ₐ a.g e = aid _ :=
  by simpa [cut] using congrArg (· ≫ₐ bip.fst) (h.back_cut t)

lemma filter_g (t : Thin e) : a.filter e ≫ₐ a.g e = a.g e := by
  rw [filter,Mor.seq_assoc,h.back_g t,Mor.seq_aid]

lemma epic (t : Thin e) : (a.g e).Epic :=
  .of_seq <| (h.back_g t).symm ▸ (Mor.IsIso.aid _).epic

lemma back_monic (t : Thin e) : (a.back e).Monic :=
  .of_seq <| (h.back_g t).symm ▸ (Mor.IsIso.aid _).monic

lemma orth (t : Thin e) : a.back e ≫ₐ a.g eᶜ = 0 :=
  by simpa [cut] using congrArg (· ≫ₐ bip.snd) (h.back_cut t)

lemma off (t : Thin e) : a.filter e ≫ₐ a.g eᶜ = 0 := by
  simp [filter,h.orth t]
lemma back_rat (t : Thin e) : (a.Y e).Rat X (a.back e) := by
  let B := (a.Y e).bip (a.Y eᶜ)
  have i : (a.Y e).Rat B bip.inl :=
    by
      have i := (a.Y e).rat_map B bip.inl
      erw [Bundle.map_inl] at i
      exact i
  rw [back,dite_eq_left (h.both t)]
  exact i.seq (Bundle.Rat.inv ((a.g_rat e).lift (a.g_rat eᶜ)))

lemma rat (t : Thin e) : X.Rat X (a.filter e) :=
  (a.g_rat e).seq (h.back_rat t)

variable {Z : R.G} {f g : Mor Z X.gen}

lemma ext (t : Thin e) (x : f ≫ₐ a.g e = g ≫ₐ a.g e)
    (y : f ≫ₐ a.g eᶜ = g ≫ₐ a.g eᶜ) : f = g :=
  (h.both t).cancel_right.mp (by simp only [cut,bip.seq_lift,x,y])

lemma compl (t : Thin e) : a.filter eᶜ = aid _ - a.filter e := by
  have v := h.off t.compl
  rw [compl_compl] at v
  apply h.ext t <;> simp [Mor.sub_seq,h.filter_g t,h.filter_g t.compl,h.off t,v]

lemma law (t : Thin e) :
    (len _).rk (a.filter e) = (haarProb G).real e * len _ X.gen := by
  rw [filter,(len _).rk_seq_monic _ (h.back_monic t),(len _).rk_epic (h.epic t)]
  exact h.rank t
lemma on_sub (t : Thin e) (u : Thin d) (l : d ⊆ e) :
    a.filter e ≫ₐ a.g d = a.g d := by
  obtain ⟨y,w⟩ := h.nested t u l
  rw [← w, ← Mor.seq_assoc,h.filter_g t]

lemma orth_sub (t : Thin e) (u : Thin d) (l : d ⊆ eᶜ) :
    a.back e ≫ₐ a.g d = 0 := by
  obtain ⟨y,w⟩ := h.nested t.compl u l
  rw [← w, ← Mor.seq_assoc,h.orth t,Mor.zero_seq]

lemma off_sub (t : Thin e) (u : Thin d) (l : d ⊆ eᶜ) :
    a.filter e ≫ₐ a.g d = 0 := by
  rw [filter,Mor.seq_assoc,h.orth_sub t u l,Mor.seq_zero]

/-- Detect by splitting a cell in two. -/
lemma split (t : Thin e) (u : Thin d)
    (x : f ≫ₐ a.g (e ∩ d) = g ≫ₐ a.g (e ∩ d))
    (y : f ≫ₐ a.g (e ∩ dᶜ) = g ≫ₐ a.g (e ∩ dᶜ)) :
    f ≫ₐ a.g e = g ≫ₐ a.g e := by
  have b := t.inter u
  have c := t.inter u.compl
  obtain ⟨p,v⟩ := h.nested t b Set.inter_subset_left
  obtain ⟨q,w⟩ := h.nested t c Set.inter_subset_left
  let i := a.back (e ∩ d) ≫ₐ a.g e
  have r : i ≫ₐ p = aid _ := by rw [Mor.seq_assoc,v,h.back_g b]
  have m : i.Monic := .of_seq <| r.symm ▸ (Mor.IsIso.aid _).monic
  have epi : q.Epic := .of_seq <| w.symm ▸ h.epic c
  have l : ExactA i q := by
    apply (len_faithful _).exact_of_rk_add
    · rw [Mor.seq_assoc,w,h.orth_sub b c (by grind)]
    · rw [(len _).rk_monic m,(len _).rk_epic epi]
      change (a.Y _).rank + (a.Y _).rank = (a.Y _).rank
      rw [h.rank t,h.rank b,h.rank c,← add_mul]
      exact congrArg (· * X.rank) (measureReal_inter_add_sdiff u.measurableSet)
  let j := (f ≫ₐ a.g e) - (g ≫ₐ a.g e)
  have z : j ≫ₐ q = 0 := by simp [j,Mor.sub_seq,w,y]
  have s : l.lift m j z = 0 := by
    rw [← Mor.seq_aid (l.lift ..),← r,← Mor.seq_assoc,l.lift_seq]
    simp [j,Mor.sub_seq,v,x]
  exact sub_eq_zero.mp <| show j = 0 by rw [← l.lift_seq m j z,s,Mor.zero_seq]

lemma inter (t : Thin e) (u : Thin d) :
    a.filter e ≫ₐ a.filter d = a.filter (e ∩ d) := by
  apply h.ext u
  · apply h.split u t
    · rw [Set.inter_comm d,Mor.seq_assoc,h.on_sub u (t.inter u) Set.inter_subset_right,
        h.on_sub t (t.inter u) Set.inter_subset_left,h.filter_g (t.inter u)]
    · have b := u.inter t.compl
      rw [Mor.seq_assoc,h.on_sub u b Set.inter_subset_left,h.off_sub t b Set.inter_subset_right,
        h.off_sub (t.inter u) b (by grind)]
  · rw [Mor.seq_assoc,h.off u,Mor.seq_zero,h.off_sub (t.inter u) u.compl (by grind)]
lemma coupon (t : Thin e) : Coupon X (a.filter e) (max (a.Y e).deg 0) :=
  ⟨_,a.r e,_,h.back_g t,rfl,le_max_left ..⟩

lemma slide {X' : R.Bundle} {a' : Slices G X'} (h' : a'.Valid) {f : Mor X.gen X'.gen}
    (t : Thin e) (v : ∀ d, Thin d → ∃ y, f ≫ₐ a'.g d = a.g d ≫ₐ y) :
    Patch f f (a.filter e) (a'.filter e) := by
  obtain ⟨_,x⟩ := v _ t
  obtain ⟨_,y⟩ := v _ t.compl
  apply h'.ext t
  · rw [Mor.seq_assoc,Mor.seq_assoc,h'.filter_g t,x, ← Mor.seq_assoc,h.filter_g t]
  · rw [Mor.seq_assoc,Mor.seq_assoc,h'.off t,Mor.seq_zero,y, ← Mor.seq_assoc,h.off t,
      Mor.zero_seq]

end Valid

def reel (h : a.Valid) (k : a.Affordable) : Reel G X where
  proj := a.filter
  rat := h.rat
  inter := h.inter
  compl := h.compl
  law := h.law
  economy q M := by
    obtain ⟨_,s,v⟩ := k q M
    exact ⟨_,s,fun n => ⟨_,fun i =>
      ⟨le_max_right .., h.coupon (Through.of q (M.thin n i).hasThinBoundary).thin⟩,v n⟩⟩

end Slices
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
