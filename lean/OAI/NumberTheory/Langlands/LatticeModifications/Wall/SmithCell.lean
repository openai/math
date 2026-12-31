module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Smith
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-!
# Lifting a glaze to a new cell
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O L D : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U V W : Space R.k}

namespace Portico
variable {M : Model O T} {X : Model L T} {Y : Model D T} {src : U ⟶ M.space}
  {v : V ⟶ X.space} {w : W ⟶ Y.space}

namespace Shift

@[ext] lemma ext {σ τ : Shift X v M src} (h : σ.map = τ.map) (e : σ.via = τ.via) : σ = τ := by
  cases σ; cases τ; cases h; cases e; rfl

variable (σ : Shift Y w X v) (τ : Shift X v M src)

def trans : Shift Y w M src :=
  ⟨σ.map.trans τ.map, show σ.map.layer.e * _ = _ by rw [σ.unit, τ.unit, one_mul],
   σ.equivariant.trans τ.equivariant, σ.via ≫ τ.via,
   by rw [Category.assoc, τ.comm, ←Category.assoc, σ.comm]; rfl, σ.cover⟩

lemma trans_sp : (σ.trans τ).sp = σ.sp ≫ τ.sp := rfl

lemma trans_spMap : (σ.trans τ).spMap.arr = σ.spMap.arr ≫ τ.spMap.arr := by
  ext A a : 1
  exact GD.Restrict.Arrow.ext rfl rfl (Reframe.Arrow.ext rfl (Shape.Actor.lower_lower ..).symm)

lemma trans_total : (σ.trans τ).total.arr = σ.total.arr ≫ τ.total.arr := by
  ext A a : 1
  exact GD.Restrict.Arrow.ext rfl rfl (Reframe.Arrow.ext rfl (Shape.Actor.lower_lower ..).symm)

lemma splits (hs : M.param.ZarNear src)
    (a : X.Map M) (ha : a.layer.e = 1) (ea : X.act.Equivariant M.act a.map)
    (b : Y.Map X) (hb : b.layer.e = 1) (eb : Y.act.Equivariant X.act b.map)
    (ω : Shift Y w M src) (h : ω.map = b.trans a) :
    ∃ t : Shift Y w X (pb.fst a.map src), t.map = b ∧ ω = t.trans (shiftPB src hs a ha ea) := by
  exact ⟨⟨b, hb, eb, pb.lift (w ≫ b.map) ω.via (by rw [ω.comm, h]; rfl), rfl, ω.cover⟩,
    rfl, ext h rfl⟩

end Shift

/-- Portico over a plain-target arch and realizing a glaze with shifted source. -/
structure Fired {N : Model O' T'} (Q : Portico X N v)
    {P : Arch M (.plain S' O'.level) T' src} (g : P.Glaze O') (τ : Shift X v M src) : Prop where
  tgt : Q.tgt ≫ N.map ≫ O'.forget = τ.via ≫ P.tgt
  actor {A} (a : (X.gd.restrict v).arr A) :
    (Q.map.arr.app a).actor = (P.map.arr.app (τ.total.arr.app a)).actor
  top : Q.top = τ.sp ≫ g.top
  topMap : Q.topMap.arr = τ.spMap.arr ≫ g.map.arr

variable {N : Model O' T'} {P : Arch M (.plain S' O'.level) T' src}
    {Q : Portico X N v} {g : P.Glaze O'} {τ : Shift X v M src}

lemma Fired.pre (h : Q.Fired g τ) (σ : Shift Y w X v) :
    (Q.pre σ).Fired g (σ.trans τ) where
  tgt := by
    change (σ.via ≫ Q.tgt) ≫ _ = _
    rw [Category.assoc, h.tgt]; rfl
  actor a := by rw [Shift.trans_total]; exact h.actor _
  top := by rw [pre_top, h.top]; rfl
  topMap := by rw [pre_topMap, h.topMap, Shift.trans_spMap]; rfl

lemma Lifts.fired {G : Arch M O' T' src} (h : Q.Lifts (G.preArch τ)) (e : G.Realizes g) :
    Q.Fired g τ where
  tgt := by
    rw [←Category.assoc, h.tgt]
    change (τ.via ≫ G.tgt) ≫ _ = _
    erw [Category.assoc, e.tgt]; rfl
  actor a := by
    rw [←e.actor]
    refine (Shape.Actor.lower_refl _).symm.trans ?_
    exact congrArg (fun f => (f.app a).actor) h.arr
  top := by rw [←e.top]; exact h.top
  topMap := by rw [←e.topMap, h.topMap]; exact pre_topMap _ _

end Portico

open Portico

lemma Arch.Glaze.castCell [SmithAPI R] {A : Ordnance S} {B : Ordnance S'}
    {X : A.Cell O} {src : U ⟶ X.M.space}
    {P : Arch X.M (.plain S' O'.level) B.T src}
    (g : P.Glaze O') (h : P.Holds A.N B.N) (K : B.Cell O') :
    ∃ (Y : A.Cell O) (a : X.Arrow Y), a.layer = .refl _ ∧
      ∀ {L} {Z : A.Cell L} (b : Y.Arrow Z)
        {W : Space R.k} {w : W ⟶ Z.M.space} (σ : Shift Z.M w X.M src),
        σ.map = (a.trans b).map →
        ∃ Q : Portico Z.M K.M w, Q.Fired g σ := by
  obtain ⟨G,e,hG⟩ := g.inflate K.nice.layer
  obtain ⟨M,m,n,l,em,eqv,lift⟩ := (hG h).refineModel X.nice K.nice K.loose
  have hm : m.layer.e = 1 := by rw [em]; rfl
  refine ⟨⟨M,n,l,X.high⟩, ⟨m,hm,eqv⟩, em, ?_⟩
  obtain ⟨Q,hQ⟩ := lift (shiftPB src P.cover m hm eqv) rfl
  intro L Z b W w σ hh
  obtain ⟨t, -, rfl⟩ := Shift.splits P.cover m hm eqv b.map b.unit b.equivariant σ hh
  exact ⟨Q.pre t, (hQ.fired e).pre t⟩


namespace Portico
variable {M : Model O T} {N : Model O' T'} {src : U ⟶ M.space}

abbrev recipient (_ : Portico M N src) := N

lemma pull_hrz_of_raw (Q : Portico M N src) (P : Arch M (.plain S' O'.level) T' src)
    (ht : Q.tgt ≫ N.map ≫ O'.forget = P.tgt)
    (ha : ∀ {A} (a : (M.gd.restrict src).arr A), (Q.map.arr.app a).actor = (P.map.arr.app a).actor)
    (w : S'.Panel → ℝ) :
    EPicR.pull Q.spMap (N.special.hrz w) = EPicR.pull P.spMap (P.recipient.special.hrz w) := by
  by_cases h : (1 : ℕ∞) ≤ O'.level
  · rw [Special.hrz_eq _ h, P.recipient.special.hrz_eq h,
      ← EPicR.pull_comp, ← EPicR.pull_comp]
    have obj : Q.sp ≫ N.special.low h = P.sp ≫ P.recipient.special.low h :=
      congrArg (fun f => pb.snd .. ≫ f ≫ Space.prod.snd ≫ S'.forget h) ht
    refine DFunLike.congr_fun (pull_eq_of_arr obj ?_) _
    let u := Q.spMap.trans (N.special.lowMap h)
    let v := P.spMap.trans (P.recipient.special.lowMap h)
    ext A a : 1
    refine Reframe.Arrow.ext ((u.src a).trans ?_) ?_
    · rw [obj]
      exact (v.src a).symm
    · exact congrArg (Shape.Actor.lower h) (by rw [Q.sp_actor, P.sp_actor, ha])
  · have h' : ¬ (1 : ℕ∞) ≤ (Layer.plain S' O'.level).level := h
    unfold Special.hrz
    rw [dite_eq_right h, dite_eq_right h']
    simp

end Portico
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
