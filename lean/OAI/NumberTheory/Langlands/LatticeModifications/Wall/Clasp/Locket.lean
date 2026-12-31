module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cameo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
import OAI.NumberTheory.Langlands.AG.Shade

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


namespace Clasp

open Space Shape
variable {c : Clasp S} {D : Setting R} {O : Screen D S} {β : Type}

section

variable (H : Screen D S)
  (m : H.toLayer.reed.Map (Reed.colors c.act β)) {A : R.Alg}

private lemma root (y : c.site H m.eqv.le A) :
    c.f.app y.1.2 = (colors.proj c.f β).app (m.f.app y.1.1) :=
  y.2.symm.trans (m.base _).symm

private def leaf : (c.site H m.eqv.le).Pt → β :=
  Pt.lift (fun y => colors.ink _ _ (root H m y)) (by
    intro A B φ y t
    change colors.ink (m.f.app (H.toLayer.reed.Y.map φ _)) (c.Z.map φ _) _ _ = _
    simp only [m.f.naturality]
    exact colors.ink_map ..)

private lemma spring : IsLocallyConstant (leaf H m) := by
  intro s
  rw [pt_isOpen]
  intro A y
  exact (colors.read (m.f.app y.1.1)).lc (𝟙 A) y.1.2
    (by rw [Space.map_id]; exact (root H m y).symm) s

private lemma sprig (y w : c.site H m.eqv.le A)
    (a : S.Actor H.level A) (ha : a.Fits 0)
    (v : (S.gd c.l).arr A) (hv : v.actor = Actor.lower m.eqv.le a)
    (hw₁ : H.spAct.act a y.1.1 ha = w.1.1) (e)
    (hw₂ : c.act.act v y.1.2 e = w.1.2) (t) :
    leaf H m (point w t) = leaf H m (point y t) := by
  have ey : m.f.app w.1.1 = (colors.action c.act β).act v (m.f.app y.1.1)
      (e.trans (root H m y)) :=
    (congrArg _ hw₁.symm).trans ((m.eqv.action ..).trans
      ((colors.action c.act β).act_congr
        (Reframe.Arrow.ext (e.trans (root H m y)).symm hv.symm) rfl))
  change colors.ink _ _ (root H m w) t = _
  simp only [colors.ink, ey, colors.read_act]
  exact congrFun (Coloring.color_act' _ _ _ _ _ y.1.2 (by rwa [Space.map_id]) _
    ((c.act.act_congr (Space.map_id ..) rfl).trans hw₂) _) t

end

private lemma amber (h : c.Bow) {k : D.Stone → β} {p} (hp : c.Pigment k p)
    (r : β → D.Stone) (hr : ∀ d, c.Rest O d (r (k d)))
    (H : Screen D S) (g : H.toLayer.Map O.toLayer) (hg : g.Reads H.reading O.reading)
    (m : H.toLayer.reed.Map (Reed.colors c.act β)) (hm : m.Reads H.reading.scan p) :
    Nonempty (c.Amber O H m.eqv.le g) := by
  refine ⟨⟨r ∘ leaf H m, (spring H m).comp r,
    fun x y a b v d e f k t => congrArg r (sprig H m x y a b v d e f k t), ?_⟩⟩
  intro P x y hy
  have compat : (S.forget le_top).app x = c.f.app y.1.2 :=
    (S.forget_forget x le_top m.eqv.le).symm.trans ((congrArg _ hy).trans y.2)
  obtain ⟨Q,φ,i,hi,rel⟩ := h.glimpse x _ compat
  let w := (c.site H _).map φ y
  obtain ⟨d,hd⟩ := H.reading.surj i w.1.1 (by
    change H.spBase.app (H.sp.map _ _) = _
    rw [hi,Space.Hom.naturality,Space.Hom.naturality,hy])
  have hpick : m.f.app w.1.1 = p.pick i d := by rw [← hd]; exact hm i d
  have hue : leaf H m (point w Q.star) = k d := by
    change colors.ink _ _ (root H m w) Q.star = _
    simp only [colors.ink,hpick]
    exact hp Q rel d _
  unfold w at hue
  rw [point_map,P.star_eq (primeMap φ Q.star)] at hue
  obtain ⟨d',hd',pick⟩ := hr d Q rel
  refine ⟨Q,φ,i,d',hi,rel,by rwa [Function.comp_apply,hue],?_⟩
  rw [pick,← hg,hd]
  exact g.sp.naturality φ _

lemma Bow.captures (h : c.Bow) [Rainy R] [ColorAPI R]
    (cameo : ∀ {D} (O : Screen D S), O.Valid → c.Cameo O) : c.Captures := by
  intro D O hv
  obtain ⟨β,_,k,r,hk,hr⟩ := (cameo O hv).rest
  obtain ⟨p,hp⟩ := h.chip hk
  obtain ⟨I,hi,⟨m,hm⟩,-⟩ := Rainy.realize p ((ColorAPI.clear h.branch _).colors β)
  exact ⟨I,m.eqv.le,hi,fun H f g hf hg =>
    amber h hp r hr H g hg (f.reed.trans m) (Reed.Map.Reads.trans (q := I.reading.scan) hf hm)⟩

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
