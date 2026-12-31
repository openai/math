module
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Toe

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Pays
public import OAI.NumberTheory.Langlands.DG.Stem.Neg
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Lens

/-!
# Bounded tuples on the heart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Filter Stem

variable {I : Type} {U : UFrame I} {b c : Bay U}

structure Foam (b : Bay U) (X : b.germ.Obj) : Prop where
  bulk : b.Bulk X
  high : ∀ᶠ i in U.f, (b.P i).High (-1) (X i)
  low : ∀ᶠ i in U.f, (b.P i).Low (-1+1) (X i)

lemma Foam.pays {X f} (x : Foam b X) (p : b.Pays c f) : Foam c (f X) :=
  ⟨p.bulk x.bulk,p.high _ _ x.high,p.low _ _ x.low⟩

lemma Foam.neg {X Y} (x : Foam b X) (y : Foam b Y) : b.germ.NoNeg X Y :=
  Stem.noNeg ((x.high.and y.low).mono fun _ h => noNeg_low h.1 h.2)

variable [RoofLaw] [BUP.Law] [U.CI]

def Cash (b : Bay U) (Z : b.sky.Obj) : Prop :=
  ∃ V, Nonempty (b.arch.h.obj V ≅ Z) ∧ b.price.High (-1) V ∧ b.price.Low (-1+1) V

lemma Foam.cash [b.Coins] {X} (x : Foam b X) : Cash b (b.sail.h.obj X) :=
  let ⟨_,t⟩ := Bay.ticket_exists x.bulk
  ⟨_,⟨t.some.symm⟩,t.high x.high,t.low x.low⟩

lemma Cash.stays {X Y} (e : X ≅ Y) : Cash b X → Cash b Y :=
  fun ⟨_,⟨i⟩,p⟩ => ⟨_,⟨i ≪≫ e⟩,p⟩

lemma Cash.out {V} (x : Cash b (b.arch.h.obj V)) :
    b.price.High (-1) V ∧ b.price.Low (-1+1) V :=
  let ⟨_,⟨i⟩,h,l⟩ := x
  let j := b.arch.h.preimageIso i
  ⟨b.price.high_iso h j, b.price.low_iso l j⟩

lemma arch_lens : Lens (Cash b) b.arch.h where
  stays := Cash.stays
  bij _ _ := ⟨b.arch.h.map_injective,b.arch.h.map_surjective⟩
  neg x y := noNeg_low x.out.1 y.out.2

omit [RoofLaw] [BUP.Law] in
private lemma noNeg_ff {C D : DGCat.{0}} [Stable C] [Stable D]
    {F : C.Obj ⥤ D.Obj} [F.Full] (e : Exact F) {X Y} (x : C.NoNeg X Y) :
    D.NoNeg (F.obj X) (F.obj Y) := by
  rw [DGCat.noNeg_shift] at x ⊢
  intro n h
  have := x n h
  refine ⟨fun f g => (cancel_mono (e.shift Y n).some.inv).mp ?_⟩
  exact @Subsingleton.elim _ F.map_surjective.subsingleton _ _

lemma cash_lens : Lens (Cash b) (𝟭 b.sky.Obj) where
  stays := Cash.stays
  bij _ _ := Function.bijective_id
  neg := by
    rintro _ _ ⟨_,⟨i⟩,h,_⟩ ⟨_,⟨j⟩,_,l⟩
    exact (noNeg_ff b.arch.exact (noNeg_low h l)).of_iso i j

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
