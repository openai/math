module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-! # Fat rows -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

lemma Rich.iso {L : Metal} {r q : Row M L.C.Obj} (h : Rich Ω L r) (i : r ≅ q) :
    Rich Ω L q := by
  obtain ⟨_,_,_,_,g,l,a,⟨j⟩⟩ := h
  exact ⟨_,_,_,_,g,l,a,⟨j ≪≫ i⟩⟩


lemma Rich.pure {L : Metal} {r : Row M L.C.Obj} (h : Rich Ω L r) :
    r.Both (L.price.Icc 0 0) := by
  obtain ⟨H,k,c,q,g,_,_,⟨i⟩⟩ := h
  have hh {x : H.C} {y : L.C.Obj} (e : (k x).1 ≅ y) : L.price.Icc 0 0 y :=
    let p := g.metal.integral.pure_iHeart (k x)
    ⟨fun _ h => L.price.high_iso (p.1 h) e, L.price.low_iso p.2 e⟩
  exact ⟨hh (x := q.src) (Row.srcIso i), hh (x := q.tgt) (Row.tgtIso i)⟩

variable {Z : DGCat.{0}} {s : Scanner Z} {r q : Row M Z.Obj}

lemma Scanner.Fat.warm (h : s.Fat Ω r) : r.Both s.Warm :=
  ⟨h.mono fun _ v => v.pure.1, h.mono fun _ v => v.pure.2⟩

lemma Scanner.Fat.iso (h : s.Fat Ω r) (i : r ≅ q) : s.Fat Ω q :=
  h.mono fun _ v => v.iso (Row.mapIso i _)

lemma Scanner.Good.row_ext (g : s.Good) (hr : s.Fat Ω r) (hq : s.Warm q.tgt)
    (a b : r ⟶ q) (h : a.src = b.src) : a = b :=
  (g.extend a.src hr hq
    (Eventually.of_forall fun _ => ⟨Row.mapHom a _, rfl⟩)).unique rfl h.symm


lemma Scanner.Good.visa (g : s.Good) (hr : s.Fat Ω r) (hq : s.Fat Ω q)
    (f : r.src ⟶ q.src)
    (v : ∀ᶠ t in s.high, (r.map (s.read t)).Visa (q.map (s.read t)) ((s.read t).map f)) :
    r.Visa q f := by
  have := g.iso f (v.mono fun _ h => h.isIso)
  obtain ⟨a, ea, -⟩ := g.extend f hr hq.warm.2 (v.mono fun _ ⟨i,h⟩ => ⟨i.hom,h⟩)
  have k : ∀ᶠ t in s.high, (q.map (s.read t)).Pass (r.map (s.read t)) ((s.read t).map (inv f)) := by
    filter_upwards [v] with t h
    have e : (s.read t).map f ≫ (s.read t).map (inv f) = 𝟙 _ := by
      rw [← Functor.map_comp, IsIso.hom_inv_id, (s.read t).map_id]
    obtain ⟨i,hi⟩ := h.inv _ e
    exact ⟨_, hi⟩
  obtain ⟨b, eb, -⟩ := g.extend _ hq hr.warm.2 k
  refine ⟨⟨a,b,g.row_ext hr hr.warm.2 _ _ ?_,g.row_ext hq hq.warm.2 _ _ ?_⟩, ea⟩
  · rw [Row.comp_src, ea, eb, IsIso.hom_inv_id, Row.id_src]
  · rw [Row.comp_src, eb, ea, IsIso.inv_hom_id, Row.id_src]

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
