module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Sonde

/-!
# Token test lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Finset Filter Dust
open scoped Topology
open Vacuum


variable {F : Face} {K : Kit} {T : Tray} {A B C X : Tokens} {R : ℝ} {m : Marker}

lemma Box.same (a : Box F K R A) (s : X ⊆ A) (w : X.width = A.width) :
    Box F K R X := by
  refine ⟨s.trans a.valid, a.fits.mono s, w.symm ▸ a.supp, w.symm ▸ a.nonneg, ?_⟩
  intro c; unfold Tokens.widthR; rw [w]; exact a.bound c

lemma Box.principal (a : Box F K R A) (p : Principal A X) : Box F K R X :=
  a.same p.subset p.width

lemma Box.split (a : Box F K R A) : ∃ X, Principal A X :=
  K.hasPrincipal _ a.valid a.nonneg

namespace TestWord

lemma same (a : TestWord F K R A m) (s : X ⊆ A) (w : X.width = A.width)
    (h : m.word ⊆ X) : TestWord F K R X m :=
  ⟨a.toBox.same s w,a.marked.mono s h,a.slots⟩

lemma principal (a : TestWord F K R A m) (p : Principal A X) : TestWord F K R X m := by
  refine a.same p.subset p.width (fun _ t => ?_)
  obtain ⟨s,h,rfl⟩ := Marker.mem_word.mp t
  exact p.marks _ (a.marked.subset t) _ _ rfl

end TestWord

lemma crop_width (A : Tokens) (s) : (crop {s} A).widthR = restrict A.widthR s := by
  ext c
  simp only [crop,Tokens.widthR,Tokens.width_onSlots,Vacuum.restrict,mem_singleton]
  split; rfl; exact Rat.cast_zero

lemma crop_blank (b : Blank B) (s) : Blank (crop {s} B) := by
  refine ⟨fun _ t => b.unmarked _ (crop_sub _ _ t), ?_⟩
  ext c; rw [crop,Tokens.width_onSlots,b.nil,Pi.zero_apply]; simp

lemma scale_eq (r : RateCard) (m : Marker) :
    r.scale.unit m = ∏ s ∈ m.slots, r.rate (m.token s).pay := by
  rw [Scale.unit,Marker.word,prod_image (fun _ _ _ _ e => congrArg Token.slot e)]
  rfl

namespace TestWord

lemma crop_eq (a : TestWord F K R A m) : crop F.slots A = A := crop_id a.fits.slots

lemma scale (a : TestWord F K R A m) (r : RateCard) :
    r.scale.unit m = ∏ s ∈ F.slots, r.rate (m.token s).pay := by rw [scale_eq,a.slots]

variable {s : ℕ} {L : ℝ}

lemma stow (a : TestWord F T.kit R A m) (b : Blank B) (k : B ⊆ A)
    (d : Disjoint X B) (g : s ∈ F.slots) :
    Stow T s (m.token s) (crop {s} X) (crop {s} B) := by
  rw [←a.slots] at g
  refine ⟨⟨crop_blank b s,(crop_sub _ _).trans (k.trans a.valid), fun _ t =>
      mem_singleton.mp (Tokens.mem_onSlots.mp t).2⟩,
    d.mono (crop_sub ..) (crop_sub ..), ?_⟩

  intro u hu
  have t : u ∈ B := crop_sub _ _ hu
  refine a.marked.before _ (mem_sdiff.mpr ⟨k t, ?_⟩) _ (Marker.token_mem g)
  intro h; obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp h
  exact b.unmarked _ t _ _ rfl

lemma pay_bound (a : TestWord F T.kit R A m) (p : A.Plain)
    (l : R + (T.kit.tokens.slack : ℝ) ≤ L) : UpTo L A.pay := by
  intro c
  refine le_trans ?_ l
  refine le_trans ?_ (add_le_add (a.bound c) (le_refl _))
  unfold width Tokens.widthR
  exact_mod_cast (p.upper c).trans (add_le_add le_rfl (Tokens.slack_mono a.valid))

lemma balloon (a : TestWord F T.kit R A m) (p : A.Plain)
    (n : T.Names) (l : R + (T.kit.tokens.slack : ℝ) ≤ L)
    (g : s ∈ F.slots) :
    Balloon T F s (m.token s) L (crop {s} A) := by
  have x : crop {s} A ⊆ A := crop_sub _ _
  have y := Tokens.pay_mono x
  have gm : s ∈ m.slots := a.slots.symm ▸ g
  have e : (crop {s} A).pay.slots = {s} := by
    have w : A.slots = F.slots :=
      (Tokens.pay_slots _).symm.trans (a.pay_slots.trans a.slots)
    rw [Tokens.pay_slots]
    change (A.onSlots {s}).slots = _
    rw [Tokens.slots_onSlots,w,inter_eq_right.mpr (singleton_subset_iff.mpr g)]

  refine ⟨x.trans a.valid,p.mono x,(image_subset_image y).trans (p.face a.fits a.supp),
    ⟨⟨y.trans (p.badges n a.valid),g,e⟩, ?_, rfl, ?_⟩,
    (a.pay_bound p l).sub y⟩
  · exact mem_image_of_mem _ (Tokens.mem_onSlots.mpr
      ⟨a.marked.subset (Marker.token_mem gm),mem_singleton_self _⟩)
  · intro b t
    have h : b.slot ∈ (crop {s} A).pay.slots := mem_image_of_mem _ t
    rw [e,mem_singleton] at h
    exact (a.marked.pay gm).2 _ (y t) h

end TestWord

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
