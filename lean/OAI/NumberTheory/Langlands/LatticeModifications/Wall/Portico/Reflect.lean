module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Together
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Pinches.Pinch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Hears.Audition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmithCell

/-!
# Calls and prices through fired ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Ordnance Lab Lamp

namespace Portico
variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {L O : Layer S} {O' : Layer S'} {T : Trait S} {T' : Trait S'}
  {M : Model O T} {N : Model O' T'} {X : Model L T}
  {U V : Space R.k} {src : U ⟶ M.space} {v : V ⟶ X.space}


variable {σ : A.D.Stone → B.D.Stone}
  {dot : Badge S' R.home → Badge S R.home → Prop}
  {rel : B.Call → A.Call → Prop}

lemma Hears.pre {P : Portico M N src} (h : P.Hears σ dot rel)
    (s : Shift X v M src) : (P.pre s).Hears σ dot rel := by
  intro c e hc he hr y t b
  have through : src.app (s.via.app y) = s.map.map.app (v.app y) := by
    rw [← comp_app,s.comm]
    rfl
  refine h c e hc he hr (s.via.app y) ?_ ?_
  · rw [through,shift_base _ s.unit]
    exact t
  rw [through,← comp_app s.map.map,s.map.over,comp_app,s.map.layer.base,b]
  exact S.forget_forget ..

variable {P : Arch M (.plain S' O'.level) T' src}
  {Q : Portico X N v} {s : Shift X v M src}

structure Reflects (Q : Portico X N v)
    (P : Arch M (.plain S' O'.level) T' src) (s : Shift X v M src) : Prop where
  tgt : Q.tgt ≫ N.map ≫ O'.forget = s.via ≫ P.tgt
  actor {C} (a : (X.gd.restrict v).arr C) :
    (Q.map.arr.app a).actor = (P.map.arr.app (s.total.arr.app a)).actor

lemma Reflects.hears (e : Q.Reflects P s) (h : P.Hears σ dot rel) :
    Q.Hears σ dot rel := by
  intro c d hc hd hr u t b
  obtain ⟨p,bp,hdot,g⟩ := h.pre s c d hc hd hr u t b
  refine ⟨p,?_,hdot,g⟩
  change ((Q.tgt ≫ N.map ≫ O'.forget).app u).2 = _
  rw [e.tgt]
  exact bp

lemma Fired.reflectsShift
    {L' : Layer S} {Y : Model L' T} {W : Space R.k} {w : W ⟶ Y.space}
    {t : Shift Y w M src} {g : (P.preArch t).Glaze O'}
    {r : Shift X v Y w} (e : Q.Fired g r) : Q.Reflects P (r.trans t) where
  tgt := e.tgt
  actor a := by
    rw [Shift.trans_total]
    exact e.actor _


lemma Shift.gate_together (s : Shift X v M src) :
    Together (s.spMap.trans (M.special.gd.restrictMap (M.gate src)))
      ((X.special.gd.restrictMap (X.gate v)).trans s.map.special.gdMap) :=
  ⟨s.gate_comm,rfl⟩

private lemma pic {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f g : X ⟶ Y} {u : GD.Map G H f} {v : GD.Map G H g} (e : Together u v) (d) :
    EPicR.pull u d = EPicR.pull v d := by
  obtain ⟨rfl,a⟩ := e
  cases u; cases v; cases a; rfl

lemma Reflects.pull {α} (d : Dial S' α) (e : Q.Reflects P s) (w) :
    EPicR.pull Q.spMap (d.price _ w) =
    EPicR.pull s.spMap (EPicR.pull P.spMap (d.price _ w)) := by
  rw [← EPicR.pull_comp]
  refine (Q.pull_hrz_of_raw (P.preArch s) e.tgt e.actor (d.width w)).trans ?_
  exact pic ⟨P.pre_sp s, P.pre_spMap s⟩ _


lemma Reflects.price {M : Model O A.T} {src : U ⟶ M.space}
    {P : Arch M (.plain S' O'.level) T' src}
    {Z : A.Cell L} {v : V ⟶ Z.M.space}
    {s : Shift Z.M v M src} {Q : Portico Z.M N v}
    {α β} [Finite α] {E : A.Edition β} {d : Dial S' α}
    (e : Q.Reflects P s) {g} (pin : E.Pinches d g P) (ok : E.ok Z) (w) :
    EPicR.pull (Z.M.special.gd.restrictMap (Z.M.gate v)) (E.price Z (rx g w)) =
    EPicR.pull Q.spMap (d.price _ w) := by
  obtain ⟨_,a,b⟩ := pin.eq w
  rw [← b Z ok s.map s.unit s.equivariant,e.pull d,← a,← EPicR.pull_comp,← EPicR.pull_comp]
  exact pic s.gate_together.symm _

end Portico
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
