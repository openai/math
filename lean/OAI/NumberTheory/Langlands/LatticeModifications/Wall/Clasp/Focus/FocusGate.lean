module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Focus.FocusRay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

open GD Rain Ordnance
variable {R : Roster} {S : Shape R}
  {D : Setting R}

namespace Clasp.Focus

variable {a : ℕ} {c : Clasp S} {X : Film D S} {e : (X.O.level : ℕ∞) ≤ c.l}
  {s : X.Y.gd.Pixel} {d : D.Stone}
  (F : c.Focus a X.O.level) (q : c.Choice X.screen e d)
  {A B : R.Alg}


local notation "𝒫" => X.r.piece s a d

private lemma ray_bridge [PerfectRing A R.p]
    (g : (X.hearth c e).gd.arr A)
    {x y : RootPt X.Y A}
    (src : g.src.1.1 = x.pt) (zs : F.aligns x.badge g.src.1.2)
    (tgt : ((X.hearth c e).gd.tgt.app g).1.1 = y.pt)
    (zt : F.aligns y.badge ((X.hearth c e).gd.tgt.app g).1.2) :
    ∃ u h, x.act u h = y ∧ Actor.lower le_top u = Actor.lower e g.actor := by
  let v : (S.gd c.l).arr A := ⟨c.f.app g.src.1.2,g.actor,g.fits⟩
  obtain ⟨u,h,b,k⟩ := F.bridge e zs zt v rfl rfl
  refine ⟨u,h,RootPt.ext b (Eq.trans ?_ tgt),k⟩
  exact X.Y.act.act_congr k src.symm

lemma door [PerfectRing A R.p] {x y : (𝒫).space A}
    {g} (w : (c.dial X e s d).Edge g ((F.beam q).app x) ((F.beam q).app y)) :
    ∃ b, (𝒫).gd.Edge b x y ∧
      (𝒫).mapGD.arr.app b = (c.seeMap X e s d).arr.app g := by
  have nx := F.note_beam q x
  have ny := F.note_beam q y
  have gw := w.push ((X.hearth c e).gd.redMap _)
  have s' : g.val.src = ((F.beam q).app x).1 := gw.src
  have t : (X.hearth c e).gd.tgt.app g.val = ((F.beam q).app y).1 := gw.tgt
  obtain ⟨u,h,r,k⟩ := F.ray_bridge g.val
    (x := (𝒫).root x) (y := (𝒫).root y)
    (by rw [s']; exact nx.pt) (by rw [s']; exact nx.aligns)
    (by rw [t]; exact ny.pt) (by rw [t]; exact ny.aligns)
  obtain ⟨b,eb,rfl⟩ := (𝒫).exists_edge h r
  refine ⟨b,eb, Reframe.Arrow.ext ?_ (((𝒫).actor_mapGD _).trans k)⟩
  refine (eb.push (𝒫).mapGD).src.trans ?_
  change (𝒫).map.app x = g.val.src.1.1
  rw [s', MarkerPiece.map_app]
  exact nx.pt.symm

include F in
lemma clear [ChartedAPI R.k] (k : X.Tempered c e Set.univ) :
    c.ClearAt X e s d a := by
  obtain ⟨q⟩ := k.piece rfl d
  obtain ⟨hx,ha⟩ := chart_spot (s:=s) (d:=d) k
  exact ⟨F.beam q,portal R.p hx ha (𝒫).dry (F.over q)
    (fun _ => F.lift_ray q _) (fun w => F.door q w)⟩

end Clasp.Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
