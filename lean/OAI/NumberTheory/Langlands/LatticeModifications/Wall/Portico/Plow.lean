module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tiller
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Reserve

/-!
# Plowing a perturbed arrow with a tiller
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Model

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {N : Precision S} {N' : Precision S'} {U : Space R.k}
  {M : Model O T} {M' : Model O' T'} {src : U ⟶ M.space} {P : Portico M M' src}
  {s : M.FlexLift N} {s' : M'.FlexLift N'}
  {A : R.Alg}

namespace Portico

lemma filings {x y : U A} {q a} (h : s.Stirs q (src.app x) (src.app y) a)
    {B} (f : A ⟶ B) (hf : M.flexBase.app (src.app (U.map f x)) = (0 : R.Coord B)) :
    ∃ c : (M.gd.restrict src).arr B,
      c.left = U.map f x ∧ c.right = U.map f y ∧ c.val.actor = Actor.map f a ∧
      T.input.app (M.flexBase.app (src.app c.left)) = S.inputs.map f q := by
  obtain ⟨e,g,rfl,H⟩ := h
  have h := send f (⟨g,H⟩ : s.Edge _ _ _ _) (src.naturality ..).symm (src.naturality ..).symm
  refine ⟨⟨_,_,_,h.special hf⟩,rfl,rfl,rfl,?_⟩
  change T.input.app (M.flexBase.app (src.app (U.map f x))) = _
  erw [Trait.map_adjust,← M.flexBase.naturality,← src.naturality,hf,
    T.input_zero,T.adjust_at_zero]

lemma reascend [LiningAPI R] (v : O'.Valid)
    {x y : U A} {q a b}
    (j : (Layer.plain S' O'.level).Drives q
      (O'.forget.app (M'.map.app (P.tgt.app x)))
      (O'.forget.app (M'.map.app (P.tgt.app y))) b)
    (r : P.Reserved x y a b) :
    P.Reaches q x y b := by
  obtain ⟨g,hq,J⟩ := j
  refine ⟨g,hq,LiningAPI.ext v ((Prod.ext (O'.t_lift ..) (O'.base_lift ..)).trans J) ?_⟩
  intro B f _ e
  erw [O'.t_lift] at e
  change R.line.map f (M'.flexBase.app (P.tgt.app x)) = _ at e
  obtain ⟨c,hc,-,hb⟩ := r f
    (by rw [src.naturality,M.flexBase.naturality,← P.base]; exact e)
  let d := hc.push P.map
  let i := P.map.arr.app c
  have X := (congrArg M'.map.app (d.src.trans (P.tgt.naturality ..))).trans
    (M'.map.naturality ..)
  have q0 : S'.inputs.map f q = T'.input.app (O'.t.app (M'.map.app i.src)) := by
    erw [hq f e,X,O'.t.naturality,e,T'.input_zero]
  erw [O'.map_lift]
  exact (O'.lift_congr q0 hb.symm X.symm).trans
    ((M'.equivariant.act i.actor i.src i.fits).symm.trans
      ((congrArg M'.map.app (d.tgt.trans (P.tgt.naturality ..))).trans
        (M'.map.naturality ..)))

namespace Tiller

variable {I : S.inputs ⟶ S'.inputs} (t : P.Tiller I s)
  {x y : U A} {q : S.inputs A} {a : S.Actor O.level A} {b : S'.Actor O'.level A}

lemma hem (w : t.rel q x y a b) {B} (f : A ⟶ B) (c : (M.gd.restrict src).arr B)
    (hx : c.left = U.map f x) (hy : c.right = U.map f y)
    (ha : c.val.actor = Actor.map f a)
    (e : T.input.app (M.flexBase.app (src.app c.left)) = S.inputs.map f q) :
    (P.map.arr.app c).actor = Actor.map f b := by
  refine t.unique (t.nominal c) ?_ ?_
  · rw [e,hx,hy,ha]
    exact t.natural f w
  · rw [← c.edge.src,← input_eq]
    exact c.val.fits

lemma reserved (w : t.rel q x y a b) (h : s.Stirs q (src.app x) (src.app y) a) :
    P.Reserved x y a b := by
  intro B f hx
  obtain ⟨c,l,r,ha,e⟩ := filings h f hx
  exact ⟨c,⟨l,r⟩,ha,t.hem w f c l r ha e⟩

/-- Transport of the deployed arrows, respecting nominal comparisons
of vertical lines by `reserved`. The single-valued witness condition
`rel` is natural and multiplicative at source tags by `natural` and `comp`. -/
lemma plow [IsReduced A] [LiningAPI R] (v : M'.Valid) {e d}
    (h : s.Edge e a (src.app x) (src.app y)) (hq : q = T.adjust N (M.flexBase.app (src.app x)) e)
    (hd : I.app q = T'.adjust N' (M.flexBase.app (src.app x)) d) :
    ∃ b, t.rel q x y a b ∧ P.Reserved x y a b ∧
      s'.Edge d b (P.tgt.app x) (P.tgt.app y) := by
  have H : s.Stirs q (src.app x) (src.app y) a := ⟨e,h.fits,hq,h.ends⟩
  obtain ⟨b,w,D⟩ := t.run H
  rw [hd] at D
  obtain ⟨hb,u,g⟩ := D
  have r : P.Reserved x y a b := t.reserved w H
  refine ⟨b,w,r,P.conveys v h r d hb ?_⟩
  rw [← g,O'.base_lift]

/-- Replacing a plain target by a model. The tiller relation remains the same. -/
def upgrade [LiningAPI R] {Q : Arch M (.plain S' O'.level) T' src}
    (t : Q.Tiller I s) (v : O'.Valid)
    (eq : P.tgt ≫ M'.map ≫ O'.forget = Q.tgt)
    (arrow : ∀ {A} (e : (M.gd.restrict src).arr A),
      (P.map.arr.app e).actor = (Q.map.arr.app e).actor) :
    P.Tiller I s where
  rel := t.rel
  unique := t.unique
  natural := t.natural
  comp := t.comp
  nominal e := by rw [arrow]; exact t.nominal e
  run {A q x y a} h := by
    obtain ⟨b,w,j⟩ := t.run h
    refine ⟨b,w,reascend (a := a) v ?_ ?_⟩
    · change (Layer.plain S' O'.level).Drives _ ((P.tgt ≫ M'.map ≫ O'.forget).app x)
        ((P.tgt ≫ M'.map ≫ O'.forget).app y) _
      rw [eq]
      exact j
    · intro B f hx
      obtain ⟨c,hc,ha,hb⟩ := t.reserved w h f hx
      exact ⟨c,hc,ha,(arrow c).trans hb⟩

end Tiller
end Portico
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
