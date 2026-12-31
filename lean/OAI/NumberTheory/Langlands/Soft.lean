module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.Show
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.DMapSummit

/-!
# A criterion for sealing-ready detectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Enh

open CategoryTheory

variable {S D : DGCat.{0}}

/-- From isomorphisms of images, one needn't lift the specific
isomorphisms themselves. We need reflection of existence (on sequences),
plus transfer of an iso completion property for horizontal arrows.
E.g. countably directed germs.
-/
structure Soft (δ : Enh S D) : Prop where
  conservative : δ.h.ReflectsIsomorphisms
  nullSeq {x : Diag seq S} : seq.IsNull x → seq.IsNull (δ.comp x)
  nullTwr {x : Diag twr S} : twr.IsNull x → twr.IsNull (δ.comp x)
  seqReflect {x y : Diag seq S} : Nonempty (δ.comp x ≅ δ.comp y) → Nonempty (x ≅ y)
  twrReflect {x y : Diag twr S} : Nonempty (δ.comp x ≅ δ.comp y) → Nonempty (x ≅ y)
  square {X Y X' Y' : S.Obj} (u : X ⟶ Y) (v : X' ⟶ Y') :
    (∀ b : Y ≅ Y', ∃ a : X ≅ X', u ≫ b.hom = a.hom ≫ v) →
    ∀ b : δ.ob Y ≅ δ.ob Y', ∃ a : δ.ob X ≅ δ.ob X',
      δ.h.map u ≫ b.hom = a.hom ≫ δ.h.map v

end OAI.NumberTheory.Langlands.DG.Enh

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG

theorem soft_ready {B : SealBase} {s : Seal B} {m : Mode} {D : DGCat.{0}}
    {δ : Enh s.S D} (h : δ.Soft) (w : ∀ i, m.Complete (s.price i)) :
    s.Ready m δ δ where
  conservative := h.conservative
  echo := {
    up := fun u i _ b t => h.nullSeq (((w i).direct u).isNull ⟨b.bounded,t⟩)
    down := fun u i _ b t => h.nullTwr (((w i).inverse u).isNull ⟨b.bounded,t⟩) }
  cuts i _ _ _ c _ _ t a b y e := by
    let k := (s.price i).cut c y
    obtain ⟨u,v,ty⟩ := k.ext
    exact ⟨_,u,h.square _ _ ((s.price i).compareLift ty k.high k.low t a b) e⟩
  up u i X a x e := by
    have b := Price.SeqSummit.iso a (h.seqReflect e).some.symm
    have P := (w i).direct u
    obtain ⟨y,f,c⟩ := P.seqConv b
    obtain ⟨z,g,t⟩ := (seq ⤇ s.S).triCat.cone f
    exact ⟨_,_,_,_,t,c.isConst,h.nullSeq (P.isNull ((Price.seqConv_iff t).mp c).2)⟩
  down u i X a x e := by
    have b := Price.TwrSummit.iso a (h.twrReflect e).some.symm
    have P := (w i).inverse u
    obtain ⟨y,f,c⟩ := P.twrConv b
    obtain ⟨z,g,t⟩ := (twr ⤇ s.S).triCat.cone f
    exact ⟨_,_,_,_,t,c.isConst,h.nullTwr (P.isNull ((Price.twrConv_cone t).mp c).2)⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Seal
