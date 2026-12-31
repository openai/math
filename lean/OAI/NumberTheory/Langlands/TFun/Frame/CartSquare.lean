module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelShear
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Coherent frames for a tensor functor

Square calculus (`Lifts`) closed under sums, tensor products, and structural
morphisms. For Paper 1 envelope.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)

/-- A frame identifies an object with the image of another. -/
structure Frame (A : C) (X : D) where
  iso : IsoA X (F A)

namespace Frame

def refl (A) : F.Frame A (F A) := ⟨.refl _⟩

def zero : F.Frame 0 0 := ⟨F.zeroIso.symm⟩

def unit : F.Frame (tUnit C) (tUnit D) := ⟨F.unit⟩

variable {F} {A B A' B' E : C} {X Y X' Y' Z : D}
  (a : F.Frame A X) (b : F.Frame B Y) (c : F.Frame E Z)

def sum : F.Frame (bip A B) (bip X Y) :=
  ⟨(bip.iso a.iso b.iso).trans (F.bipIso A B).symm⟩

def tensor : F.Frame (A ⊗ₒ B) (X ⊗ₒ Y) :=
  ⟨(a.iso.tensor b.iso).trans (F.mul A B)⟩

/-- A pair of arrows agreeing in the frames. -/
def Lifts (f : Mor A B) (g : Mor X Y) : Prop :=
  a.iso.hom ≫ₐ F.map f = g ≫ₐ b.iso.hom

theorem lifts_aid : a.Lifts a (aid A) (aid X) := by simp [Lifts]

theorem lifts_zero : a.Lifts b 0 0 := by simp [Lifts]

theorem lifts_fst : (a.sum b).Lifts a bip.fst bip.fst := by
  simp [Lifts, sum, bip.iso]

theorem lifts_snd : (a.sum b).Lifts b bip.snd bip.snd := by
  simp [Lifts, sum, bip.iso]

theorem lifts_inl : a.Lifts (a.sum b) bip.inl bip.inl := by
  simp [Lifts, sum, bip.iso]

theorem lifts_inr : b.Lifts (a.sum b) bip.inr bip.inr := by
  simp [Lifts, sum, bip.iso]

namespace Lifts

variable {a b c} {a' : F.Frame A' X'} {b' : F.Frame B' Y'} {f : Mor A B} {g : Mor X Y}

theorem eq (h : a.Lifts b f g) :
    a.iso.hom ≫ₐ F.map f = g ≫ₐ b.iso.hom := h

theorem add {f' g'} (h : a.Lifts b f g) (k : a.Lifts b f' g') :
    a.Lifts b (f + f') (g + g') := by
  rw [Lifts, AF.map_add, Mor.seq_add, h.eq, k.eq, Mor.add_seq]

theorem neg (h : a.Lifts b f g) :
    a.Lifts b (-f) (-g) := by
  rw [Lifts, AF.map_neg, Mor.seq_neg, h.eq, Mor.neg_seq]

theorem seq {f' g'} (h : a.Lifts b f g) (k : b.Lifts c f' g') :
    a.Lifts c (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Lifts, AF.map_seq, ← Mor.seq_assoc, h.eq, Mor.seq_assoc, k.eq, Mor.seq_assoc]

theorem inv {e : IsoA A B} {d : IsoA X Y} (h : a.Lifts b e.hom d.hom) :
    b.Lifts a e.inv d.inv := by
  unfold Lifts
  calc
    _ = d.inv ≫ₐ (d.hom ≫ₐ b.iso.hom) ≫ₐ F.map e.inv := by simp
    _ = _ := by rw [← h.eq, Mor.seq_assoc, ← F.map_seq]; simp

theorem lift {f' g'} (h : a.Lifts b f g) (k : a.Lifts c f' g') :
    a.Lifts (b.sum c) (bip.lift f f') (bip.lift g g') :=
  (h.seq (b.lifts_inl c)).add (k.seq (b.lifts_inr c))

theorem desc {f' g'} (h : a.Lifts b f g) (k : c.Lifts b f' g') :
    (a.sum c).Lifts b (bip.desc f f') (bip.desc g g') :=
  ((a.lifts_fst c).seq h).add ((a.lifts_snd c).seq k)

theorem sum {f' g'} (h : a.Lifts b f g) (k : a'.Lifts b' f' g') :
    (a.sum a').Lifts (b.sum b') (bip.map f f') (bip.map g g') :=
  ((a.lifts_fst a').seq h).lift ((a.lifts_snd a').seq k)

theorem tensor {f' g'} (h : a.Lifts b f g) (k : a'.Lifts b' f' g') :
    (a.tensor a').Lifts (b.tensor b') (f ⊗ₐ f') (g ⊗ₐ g') := by
  simp only [Lifts, Frame.tensor, IsoA.tensor, IsoA.trans]
  rw [Mor.seq_assoc, ← F.mul_nat, ← Mor.seq_assoc, tMap_seq_tMap, h.eq, k.eq,
    tMap_seq, Mor.seq_assoc]

theorem shear (h : a.Lifts b f g) :
    (a.sum b).Lifts (a.sum b) (bip.shear f).hom (bip.shear g).hom :=
  (a.lifts_fst b).lift ((a.lifts_snd b).add ((a.lifts_fst b).seq h))

theorem unique {g' : Mor X Y} (h : a.Lifts b f g) (k : a.Lifts b f g') :
    g = g' := by
  have t := congrArg (· ≫ₐ b.iso.inv) (h.eq.symm.trans k.eq)
  simpa using t

theorem via_inv (h : a.Lifts b f g) :
    F.map f ≫ₐ b.iso.inv = a.iso.inv ≫ₐ g := by
  calc
    _ = a.iso.inv ≫ₐ (a.iso.hom ≫ₐ F.map f) ≫ₐ b.iso.inv := by simp
    _ = _ := by rw [h.eq]; simp

end Lifts

theorem lifts_image (f : Mor A B) :
    a.Lifts b f (a.iso.hom ≫ₐ F.map f ≫ₐ b.iso.inv) := by
  simp [Lifts]

theorem lifts_iso (e : IsoA A B) :
    a.Lifts b e.hom (a.iso.trans ((F.iso e).trans b.iso.symm)).hom :=
  a.lifts_image b e.hom


theorem lifts_refl (F : TFun C D) (f : Mor A B) :
    (refl F A).Lifts (refl F B) f (F.map f) := by simp [Lifts, refl]

theorem lifts_swap :
    (a.sum b).Lifts (b.sum a) (bip.swap A B).hom (bip.swap X Y).hom :=
  (a.lifts_snd b).lift (a.lifts_fst b)

theorem lifts_assoc :
    ((a.sum b).sum c).Lifts (a.sum (b.sum c)) (bip.assoc A B E).hom (bip.assoc X Y Z).hom :=
  let hf := (a.sum b).lifts_fst c
  (hf.seq (a.lifts_fst b)).lift ((hf.seq (a.lifts_snd b)).lift ((a.sum b).lifts_snd c))

theorem lifts_tLeft_bipIso :
    (a.tensor (b.sum c)).Lifts ((a.tensor b).sum (a.tensor c))
      ((tLeft A).bipIso B E).hom ((tLeft X).bipIso Y Z).hom :=
  (a.lifts_aid.tensor (b.lifts_fst c)).lift (a.lifts_aid.tensor (b.lifts_snd c))

theorem lifts_tRight_bipIso :
    ((a.sum b).tensor c).Lifts ((a.tensor c).sum (b.tensor c))
      ((tRight E).bipIso A B).hom ((tRight Z).bipIso X Y).hom :=
  ((a.lifts_fst b).tensor c.lifts_aid).lift ((a.lifts_snd b).tensor c.lifts_aid)

theorem lifts_tBraid :
    (a.tensor b).Lifts (b.tensor a) (tBraid A B).hom (tBraid X Y).hom := by
  simp only [Lifts, tensor, IsoA.tensor, IsoA.trans]
  rw [Mor.seq_assoc, F.braid, raₐ% tBraid_nat]

theorem lifts_tLUnit :
    ((unit F).tensor a).Lifts a (tLUnit A).hom (tLUnit X).hom := by
  simp only [Lifts, tensor, unit, IsoA.tensor, IsoA.trans]
  rw [← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, F.lunit, tLUnit_nat]

theorem lifts_tRUnit :
    (a.tensor (unit F)).Lifts a (tRUnit A).hom (tRUnit X).hom := by
  simp only [Lifts, tensor, unit, IsoA.tensor, IsoA.trans]
  rw [← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, F.runit, tRUnit_nat]

theorem lifts_tAssoc :
    ((a.tensor b).tensor c).Lifts (a.tensor (b.tensor c))
      (tAssoc A B E).hom (tAssoc X Y Z).hom := by
  simp only [Lifts, tensor, IsoA.tensor, IsoA.trans]
  have h₁ :
      (a.iso.hom ⊗ₐ b.iso.hom ≫ₐ (F.mul A B).hom) ⊗ₐ c.iso.hom =
      (a.iso.hom ⊗ₐ b.iso.hom) ⊗ₐ c.iso.hom ≫ₐ (F.mul A B).hom ▷ₐ F E := by
    rw [tMap_seq_tMap, Mor.seq_aid]
  have h₂ :
      a.iso.hom ⊗ₐ (b.iso.hom ⊗ₐ c.iso.hom ≫ₐ (F.mul B E).hom) =
      a.iso.hom ⊗ₐ (b.iso.hom ⊗ₐ c.iso.hom) ≫ₐ F A ◁ₐ (F.mul B E).hom := by
    rw [tMap_seq_tMap, Mor.seq_aid]
  simp only [h₁, h₂, Mor.seq_assoc]
  rw [F.assoc, raₐ% tAssoc_nat]

end Frame
end OAI.NumberTheory.Langlands.TFun
