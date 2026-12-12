module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map

/-!
# Peeling a cell

Given a cut stable under the differential we have sub and quotient cells on
the corresponding subsets of vertices, and can recover the whole cell as the
cone of an attachment map. In particular, a vertex of maximal degree can
always be peeled off, giving various induction principles:

* `peelInduction`: descend to the cut removing a top vertex.
* `attachInduction`: induction on cells via cone attachments,
  optionally under a condition restricting possible vertices and degrees.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow

variable {C : Type*} [Category* C] {A B : Cell C}

/-- A subset of vertices, closed under differential.

We let this choice include a decision instance, for predictable definitional
behavior of Fintype instances on both parts. -/
structure Cut (A : Cell C) where
  keep : A.ι → Prop
  [decideKeep : DecidablePred keep]
  closed {i j} : keep i → ¬ keep j → A.d i j = 0

namespace Cut
attribute [instance] decideKeep
variable (c : A.Cut)

abbrev Lo := {i // c.keep i}
abbrev Hi := {i // ¬ c.keep i}

lemma Lo.ne (i : c.Lo) (j : c.Hi) : i.val ≠ j.val :=
  fun e ↦ j.prop (e ▸ i.prop)

lemma d_zero (i : c.Lo) (j : c.Hi) : A.d i.val j.val = 0 :=
  c.closed i.prop j.prop

lemma sum {M : Type*} [AddCommMonoid M] (f : A.ι → M) :
    ∑ i : c.Lo, f i.val + ∑ j : c.Hi, f j.val = ∑ i, f i :=
  Fintype.sum_subtype_add_sum_subtype ..

@[implicit_reducible] def low : Cell C where
  ι := c.Lo
  deg i := A.deg i.val
  X i := A.X i.val
  d i j := A.d i.val j.val
  d_deg _ _ := A.d_deg _ _
  dd i j := by
    have h := A.dd i.val j.val
    rw [← c.sum] at h
    simpa [c.d_zero] using h

@[simp] lemma low_ι : c.low.ι = c.Lo := rfl
@[simp] lemma low_deg (i : c.Lo) : c.low.deg i = A.deg i.val := rfl
@[simp] lemma low_X (i : c.Lo) : c.low.X i = A.X i.val := rfl
@[simp] lemma low_d (i j : c.Lo) : c.low.d i j = A.d i.val j.val := rfl

@[implicit_reducible] def high : Cell C where
  ι := c.Hi
  deg i := A.deg i.val
  X i := A.X i.val
  d i j := A.d i.val j.val
  d_deg _ _ := A.d_deg _ _
  dd i j := by
    have h := A.dd i.val j.val
    rw [← c.sum] at h
    simpa [c.d_zero] using h

@[simp] lemma high_ι : c.high.ι = c.Hi := rfl
@[simp] lemma high_deg (i : c.Hi) : c.high.deg i = A.deg i.val := rfl
@[simp] lemma high_X (i : c.Hi) : c.high.X i = A.X i.val := rfl
@[simp] lemma high_d (i j : c.Hi) : c.high.d i j = A.d i.val j.val := rfl

/-- Subcell inclusion. -/
def incl : c.low ⟶ A where
  f i j := delta A.X i.val j
  f_deg i j h := delta_of_ne _ (ne_of_apply_ne A.deg h)
  comm i j := by
    rw [delta_comp]
    have h := comp_delta A.X (A.d i.val) j
    rw [← c.sum] at h
    symm
    simpa [c.d_zero] using h

/-- Quotient projection. -/
def proj : A ⟶ c.high where
  f i j := delta A.X i j.val
  f_deg i j h := delta_of_ne _ (ne_of_apply_ne A.deg h)
  comm i j := by
    rw [comp_delta]
    have h := delta_comp A.X (A.d · j.val) i
    rw [← c.sum] at h
    simpa [c.d_zero] using h

@[simp] lemma incl_f (i : c.Lo) (j) : c.incl.f i j = delta A.X i.val j := rfl
@[simp] lemma proj_f (i) (j : c.Hi) : c.proj.f i j = delta A.X i j.val := rfl

lemma incl_spot (i : c.Lo) : c.incl.Spot i i.val (of (𝟙 _)) :=
  ⟨⟨delta_self .., fun _ h ↦ delta_of_ne _ (Ne.symm h)⟩,
   fun _ h ↦ delta_of_ne _ (Subtype.val_injective.ne h)⟩

lemma proj_spot (i : c.Hi) : c.proj.Spot i.val i (of (𝟙 _)) :=
  ⟨⟨delta_self .., fun _ h ↦ delta_of_ne _ (Subtype.val_injective.ne (Ne.symm h))⟩,
   fun _ h ↦ delta_of_ne _ h⟩

@[reassoc (attr := simp)] lemma incl_proj : c.incl ≫ c.proj = 0 := by
  ext i j; simp [comp_f, Lo.ne]

instance : Mono c.incl where
  right_cancellation f g h := Hom.ext fun i j ↦ by
    simpa [(c.incl_spot j).pre] using congrArg (fun e ↦ e.f i j.val) h

instance : Epi c.proj where
  left_cancellation f g h := Hom.ext fun i j ↦ by
    simpa [(c.proj_spot i).post] using congrArg (fun e ↦ e.f i.val j) h

/-- Attach the high part to the low part. -/
def attach : c.high.shift (-1) ⟶ c.low where
  f i j := A.d i.val j.val
  f_deg i j h := A.d_deg _ _ (by simpa [← sub_eq_add_neg, sub_eq_iff_eq_add] using h)
  comm i j := by
    have h := A.dd i.val j.val
    rw [← c.sum, ← eq_neg_iff_add_eq_zero] at h
    simpa using h

@[simp] lemma attach_f (i : c.Hi) (j : c.Lo) : c.attach.f i j = A.d i.val j.val := rfl

@[implicit_reducible]
def equiv : c.Hi ⊕ c.Lo ≃ A.ι :=
  (Equiv.sumComm ..).trans (Equiv.sumCompl c.keep)

@[simp] lemma equiv_inl (i : c.Hi) : c.equiv (.inl i) = i.val := rfl
@[simp] lemma equiv_inr (i : c.Lo) : c.equiv (.inr i) = i.val := rfl

/-- Recover A by attaching. -/
def iso : cone c.attach ≅ A := by
  refine diagIso c.equiv
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _)))
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro (i | i) <;> simp
  · rintro (i | i) (j | j) <;> simp [d_zero]
  · rintro (i | i) <;> simp
  · rintro (i | i) <;> simp

lemma iso_hom_spot_inl (i : c.Hi) : c.iso.hom.Spot (.inl i) i.val (of (𝟙 _)) := by
  unfold iso; apply diagIso_hom_spot

lemma iso_hom_spot_inr (i : c.Lo) : c.iso.hom.Spot (.inr i) i.val (of (𝟙 _)) := by
  unfold iso; apply diagIso_hom_spot

lemma iso_inv_spot_inl (i : c.Hi) : c.iso.inv.Spot i.val (.inl i) (of (𝟙 _)) :=
  (c.iso_hom_spot_inl i).inverse _ (by simp) (by simp)

lemma iso_inv_spot_inr (i : c.Lo) : c.iso.inv.Spot i.val (.inr i) (of (𝟙 _)) :=
  (c.iso_hom_spot_inr i).inverse _ (by simp) (by simp)

@[reassoc] lemma inCone_iso : inCone c.attach ≫ c.iso.hom = c.incl := by
  ext i j
  rw [inCone_comp_f, (c.iso_hom_spot_inr i).toRow.entry, id_comp, incl_f]

end Cut

variable (A)

/-- Shift by −1 then 1. -/
def shiftCancelIso : (A.shift (-1)).shift 1 ≅ A :=
  sameIso _ (by simp) (by simp)

@[simp] lemma shiftCancelIso_hom_f : A.shiftCancelIso.hom.f = delta A.X := rfl
@[simp] lemma shiftCancelIso_inv_f : A.shiftCancelIso.inv.f = delta A.X := rfl

namespace Cut
variable {A} (c : A.Cut)

lemma delta_lo (i j : c.Lo) : delta A.X i.val j.val = delta c.low.X i j := by
  obtain rfl | h := eq_or_ne i j
  · simp
  · rw [delta_of_ne _ (Subtype.val_injective.ne h), delta_of_ne _ h]

lemma delta_hi (i j : c.Hi) : delta A.X i.val j.val = delta c.high.X i j := by
  obtain rfl | h := eq_or_ne i j
  · simp
  · rw [delta_of_ne _ (Subtype.val_injective.ne h), delta_of_ne _ h]

@[reassoc] lemma iso_proj :
    c.iso.hom ≫ c.proj = πCone c.attach ≫ c.high.shiftCancelIso.hom := by
  ext (i|i) j
  · rw [(c.iso_hom_spot_inl i).post]
    simp [comp_f, delta_hi]
  · rw [(c.iso_hom_spot_inr i).post]
    simp [comp_f, Lo.ne]

lemma card_add :
    Fintype.card c.low.ι + Fintype.card c.high.ι = Fintype.card A.ι :=
  by simpa [add_comm] using Fintype.card_congr c.equiv

end Cut

/-! ### Few vertices -/

def isoEmpty [IsEmpty A.ι] : empty C ≅ A where
  hom := 0
  inv := 0
  hom_inv_id := by ext i; exact Empty.elim i
  inv_hom_id := by ext i; exact isEmptyElim i

section one
variable [Subsingleton A.ι]

def isoOne (i : A.ι) {n : ℤ} (hn : n = A.deg i) :
    (single (A.X i)).shift n ≅ A :=
  diagIso ⟨fun _ ↦ i, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim ..⟩
    (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _))
    (by simp [hn]) (by simp [A.d_deg i i (by omega)]) (by simp) (by simp)

lemma isoOne_hom_spot (i : A.ι) {n : ℤ} (hn : n = A.deg i) (u : Unit) :
    (A.isoOne i hn).hom.Spot u i (of (𝟙 _)) := by
  unfold isoOne; apply diagIso_hom_spot

lemma isoOne_inv_spot (i : A.ι) {n : ℤ} (hn : n = A.deg i) (u : Unit) :
    (A.isoOne i hn).inv.Spot i u (of (𝟙 _)) :=
  (A.isoOne_hom_spot i hn u).inverse _ (by simp) (by simp)

end one

/-! ### Peeling a top vertex -/

abbrev TopDegree (i : A.ι) := ∀ j, A.deg j ≤ A.deg i
abbrev BotDegree (i : A.ι) := ∀ j, A.deg i ≤ A.deg j

lemma topDegree_exists [Nonempty A.ι] : ∃ i, A.TopDegree i := by
  simpa [TopDegree] using Finset.univ.exists_max_image A.deg Finset.univ_nonempty

lemma botDegree_exists [Nonempty A.ι] : ∃ i, A.BotDegree i := by
  simpa [BotDegree] using Finset.univ.exists_min_image A.deg Finset.univ_nonempty

lemma d_to_top {i : A.ι} (h : A.TopDegree i) (j : A.ι) : A.d j i = 0 :=
  A.d_deg _ _ (by have := h j; omega)

lemma d_from_bot {i : A.ι} (h : A.BotDegree i) (j : A.ι) : A.d i j = 0 :=
  A.d_deg _ _ (by have := h j; omega)

section peel
variable (i : A.ι) (hi : A.TopDegree i)
include hi

open scoped Classical in
@[implicit_reducible] def peel : A.Cut where
  keep j := j ≠ i
  closed _ h := of_not_not h ▸ A.d_to_top hi _

lemma peel_keep (j) : (A.peel i hi).keep j ↔ j ≠ i := Iff.rfl

@[implicit_reducible] def tip : (A.peel i hi).Hi := ⟨i, fun h ↦ h rfl⟩

@[simp] lemma tip_val : (A.tip i hi).val = i := rfl

lemma eq_tip (j : (A.peel i hi).Hi) : j = A.tip i hi :=
  Subtype.ext (of_not_not j.prop)

lemma subsingleton_tip : Subsingleton (A.peel i hi).Hi :=
  ⟨fun a b ↦ (A.eq_tip i hi a).trans (A.eq_tip i hi b).symm⟩

def peelSourceIso :
    (single (A.X i)).shift (A.deg i - 1) ≅ (A.peel i hi).high.shift (-1) :=
  @isoOne _ _ ((A.peel i hi).high.shift (-1)) (A.subsingleton_tip i hi) (A.tip i hi) _ rfl

lemma peelSourceIso_hom_spot (u : Unit) :
    (A.peelSourceIso i hi).hom.Spot u (A.tip i hi) (of (𝟙 _)) :=
  @isoOne_hom_spot _ _ ((A.peel i hi).high.shift (-1)) (A.subsingleton_tip i hi) (A.tip i hi) _ rfl u

def peelAttach :
    (single (A.X i)).shift (A.deg i - 1) ⟶ (A.peel i hi).low :=
  (A.peelSourceIso i hi).hom ≫ (A.peel i hi).attach

@[simp] lemma peelAttach_f (u : Unit) (j : (A.peel i hi).Lo) :
    (A.peelAttach i hi).f u j = A.d i j.val := by
  rw [peelAttach, (A.peelSourceIso_hom_spot i hi u).post, id_comp]; rfl

def peelIso : cone (A.peelAttach i hi) ≅ A :=
  coneIso _ _ (A.peelSourceIso i hi) (Iso.refl _)
    ((Category.comp_id (A.peelAttach i hi)).symm) ≪≫ (A.peel i hi).iso

lemma peelIso_hom_spot_inl (u : Unit) :
    (A.peelIso i hi).hom.Spot (.inl u) i (of (𝟙 _)) := by
  erw [peelIso, Iso.trans_hom, coneIso_hom]
  exact (((A.peelSourceIso_hom_spot i hi u).coneMap_inl _ _ _ _).comp
    ((A.peel i hi).iso_hom_spot_inl _)).congr (id_comp _)

lemma peelIso_hom_spot_inr (j : (A.peel i hi).Lo) :
    (A.peelIso i hi).hom.Spot (.inr j) j.val (of (𝟙 _)) := by
  erw [peelIso, Iso.trans_hom, coneIso_hom]
  exact (((Hom.Spot.id (A := (A.peel i hi).low) j).coneMap_inr
    (A.peelAttach i hi) (A.peel i hi).attach (A.peelSourceIso i hi).hom
    ((Category.comp_id (A.peelAttach i hi)).symm)).comp
    ((A.peel i hi).iso_hom_spot_inr j)).congr (id_comp _)

@[reassoc] lemma inCone_peelIso :
    inCone (A.peelAttach i hi) ≫ (A.peelIso i hi).hom = (A.peel i hi).incl := by
  ext j k
  rw [inCone_comp_f, (A.peelIso_hom_spot_inr i hi j).toRow.entry, ZArrow.id_comp,
    Cut.incl_f]

lemma card_peel :
    Fintype.card (A.peel i hi).low.ι + 1 = Fintype.card A.ι := by
  let : Unique (A.peel i hi).Hi := ⟨⟨A.tip i hi⟩, A.eq_tip i hi⟩
  simpa using (A.peel i hi).card_add

end peel

@[elab_as_elim] lemma peelInduction {motive : Cell C → Prop}
    (base : ∀ A [IsEmpty A.ι], motive A)
    (peel : ∀ (A) (i : A.ι) (hi : A.TopDegree i),
      motive (A.peel i hi).low → motive A) :
    motive A := by
  induction n : Fintype.card A.ι generalizing A with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp n
    exact base A
  | succ n ih =>
    have := Fintype.card_pos_iff.mp (show 0 < Fintype.card A.ι by omega)
    obtain ⟨i,hi⟩ := A.topDegree_exists
    exact peel A i hi (ih _ (by have := A.card_peel i hi; omega))

/-- Prove a property of cells satisfying an arbitrary constraint P on
vertices. You can usually infer the motive by writing
 `refine A.attachInduction P ?_ ?_ ?_ h` where h expresses
the constraint and the rest of the goal doesn't depend on h.
Or give the motive explicitly. -/
@[elab_as_elim] lemma attachInduction (P : ℤ → C → Prop) {motive : Cell C → Prop}
    (base : motive (empty C))
    (step : ∀ B, (∀ j, P (B.deg j) (B.X j)) → motive B →
      ∀ (n : ℤ) (X : C), P n X → (∀ j, B.deg j ≤ n) →
        ∀ f : (single X).shift (n - 1) ⟶ B, motive (cone f))
    (iso : ∀ {B A}, (B ≅ A) → motive B → motive A)
    (h : ∀ i, P (A.deg i) (A.X i)) :
    motive A := by
  induction A using peelInduction with
  | base A => exact iso A.isoEmpty base
  | peel A i hi ih =>
    exact iso (A.peelIso i hi)
      (step (A.peel i hi).low (fun _ ↦ h _) (ih (fun _ ↦ h _)) _ _ (h i) (fun _ ↦ hi _) _)

@[elab_as_elim] lemma coneInduction {motive : Cell C → Prop}
    (base : motive (empty C))
    (attach : ∀ B, motive B → ∀ (X : C) (n : ℤ)
        (f : (single X).shift n ⟶ B), motive (cone f))
    (iso : ∀ B A, (B ≅ A) → motive B → motive A) :
    motive A :=
  A.attachInduction (fun _ _ ↦ True) base
    (fun _ _ m _ _ _ _ ↦ attach _ m _ _) (iso _ _) (fun _ ↦ trivial)

/-! ### A vertex -/

abbrev atom (i : A.ι) : Cell C := (single (A.X i)).shift (A.deg i)

def botIncl (i : A.ι) (hi : A.BotDegree i) : A.atom i ⟶ A where
  f _ j := delta A.X i j
  f_deg _ _ h := delta_of_ne _ <| ne_of_apply_ne A.deg (by simpa [atom] using h)
  comm _ _ := by simp [atom, A.d_from_bot hi]

def topProj (i : A.ι) (hi : A.TopDegree i) : A ⟶ A.atom i where
  f j _ := delta A.X j i
  f_deg _ _ h := delta_of_ne _ <| ne_of_apply_ne A.deg (by simpa [atom] using h)
  comm _ _ := by simp [atom, A.d_to_top hi]

@[simp] lemma botIncl_f (i : A.ι) (hi : A.BotDegree i) (u : Unit) (j) :
    (A.botIncl i hi).f u j = delta A.X i j := rfl

@[simp] lemma topProj_f (i : A.ι) (hi : A.TopDegree i) (j) (u : Unit) :
    (A.topProj i hi).f j u = delta A.X j i := rfl

lemma botIncl_spot (i : A.ι) (hi : A.BotDegree i) (u : Unit) :
    (A.botIncl i hi).Spot u i (of (𝟙 _)) :=
  ⟨⟨by simp, fun _ h ↦ by simp [Ne.symm h]⟩, fun _ h ↦ (h rfl).elim⟩

lemma topProj_spot (i : A.ι) (hi : A.TopDegree i) (u : Unit) :
    (A.topProj i hi).Spot i u (of (𝟙 _)) :=
  ⟨⟨by simp, fun _ h ↦ (h rfl).elim⟩, fun _ h ↦ by simp [h]⟩

/-- If the differential is trivial for degree reasons, A decomposes as
a sum of atoms. -/
lemma sum_topProj_botIncl (h : ∀ i j, A.deg i ≤ A.deg j) :
    ∑ i, A.topProj i (fun j ↦ h j i) ≫ A.botIncl i (h i) = 𝟙 A := by
  ext i j
  simp [comp_f, atom]

namespace Cut
variable {A} (c : A.Cut)

@[reassoc] lemma botIncl_incl (i : c.Lo) (hi : A.BotDegree i.val) :
    c.low.botIncl i (fun j ↦ hi j.val) ≫ c.incl = A.botIncl i.val hi := by
  ext; simp [comp_f]

@[reassoc] lemma proj_topProj (i : c.Hi) (hi : A.TopDegree i.val) :
    c.proj ≫ c.high.topProj i (fun j ↦ hi j.val) = A.topProj i.val hi := by
  ext j
  simp [comp_f]
  exact comp_delta c.high.X (fun k ↦ delta A.X j k.val) i

end Cut

@[implicit_reducible] def through (n : ℤ) : A.Cut where
  keep i := A.deg i ≤ n
  closed h g := A.d_deg _ _ (by omega)

lemma through_keep (n : ℤ) (i) : (A.through n).keep i ↔ A.deg i ≤ n := Iff.rfl

lemma through_low (n : ℤ) (i) : (A.through n).low.deg i ≤ n := i.prop
lemma through_high (n : ℤ) (i) : n < (A.through n).high.deg i := lt_of_not_ge i.prop

end OAI.NumberTheory.Transcendence.Cell
