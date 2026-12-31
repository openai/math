module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Aura

/-! Reflected pipes and synchronized propagation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG

variable {R X Y C : DGCat.{0}} [Stable X] [Stable Y] [Stable C]
    {P : Price X.triCat} {Q : Price Y.triCat} {H : Price C.triCat} {j : Enh R X}
    {ι κ : Type} {U : Test ι} {V : Test κ}
    {a : Enh X (U.Rep C)} {b : Enh Y (V.Rep C)}
    {hot : V.Packet → Prop}

lemma pipe_iso {F G : Enh R Y} (h : Pipe P j Q F) (e : F ≅ G) : Pipe P j Q G :=
  let ⟨L,b,⟨i⟩⟩ := h
  ⟨L,b,⟨i ≪≫ e⟩⟩

lemma Aura.push (h : Aura Q H b hot) (i) {F : Enh R Y} (p : Pipe P j Q F) :
    Pipe P j H (((vert _ i).enh.comp b).comp F) := by
  obtain ⟨L,g,⟨e⟩⟩ := p
  let v := (vert _ i).enh.comp b
  refine ⟨v.comp L, ?_, ⟨eqToIso (v.comp_assoc ..) ≪≫ (v.post _).h.mapIso e⟩⟩
  rw [DGCat.Obj.comp_h]
  exact g.trans (h.vertex i)

lemma Aura.pull (h : Aura Q H b hot) (w : Stove P j) {F : Enh R Y}
    (high : ∀ q, hot q → Pipe P j H (((V.atPacket _ q).enh.comp b).comp F)) :
    Pipe P j Q F := by
  obtain ⟨_,z,hz,d,c⟩ := h.display
  obtain ⟨_,r⟩ := h.rich
  refine (w.works h.dc).reflect _ _ _ d c.direct (w.whole h.complete r ?_ hz)
  obtain ⟨v,p,l⟩ := h.flint
  refine ⟨v,p,l.mono fun t ⟨q,hq,hq',k⟩ => ⟨q,hq,hq',?_⟩⟩
  rw [← DGCat.Obj.comp_assoc]
  exact high q k

omit [Stable Y] [Stable C] in
lemma churn (L : Enh Y C) {K : Shape} (F : Enh R (K ⤇ Y)) (i : K.Obj) :
    (vert _ i).enh.comp ((L.post K).comp F) = L.comp ((vert _ i).enh.comp F) := by
  rw [← DGCat.Obj.comp_assoc, ← DGCat.Obj.comp_assoc, Strict.enh_comp, L.vert_post]

section
variable {s : Enh R (U.Rep Y)} {t : V.Packet → Enh R X}
  (e : ∀ q, hot q → Nonempty (a.comp (t q) ≅
    (((V.atPacket _ q).enh.comp b).post _).comp s))

include e

omit [Stable X] [Stable Y] [Stable C] in
private lemma shift (i) (q) (k : hot q) : Nonempty (
    ((vert _ i).enh.comp a).comp (t q) ≅
    ((V.atPacket _ q).enh.comp b).comp ((vert _ i).enh.comp s)) := by
  rw [DGCat.Obj.comp_assoc, ← churn]
  exact (e q k).map ((vert _ i).enh.post _).h.mapIso

theorem alarm {also : U.Packet → Prop} (hx : Aura P H a also) (hy : Aura Q H b hot)
    (w : Stove P j) :
    (∀ i, Pipe P j Q ((vert _ i).enh.comp s)) ↔ (∀ q, hot q → Pipe P j P (t q)) :=
  ⟨fun p q k => hx.pull w fun _ _ =>
    pipe_iso (hy.push _ (p _)) (shift e _ q k).some.symm,
   fun p i => hy.pull w fun q k =>
    pipe_iso (hx.push i (p q k)) (shift e i q k).some⟩

end

lemma fast {also : U.Packet → Prop} (hx : Aura P H a also) (hy : Aura Q H b hot)
    (w : Stove P j) {s : Enh R (U.Rep Y)} (smoke : Smokes P j U Q s) :
    ∀ i, Pipe P j Q ((vert _ i).enh.comp s) :=
  let ⟨_,_,_,d,c⟩ := hy.display
  let ⟨_,r⟩ := hx.rich
  w.boost _ _ hy.dc d c r smoke

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
