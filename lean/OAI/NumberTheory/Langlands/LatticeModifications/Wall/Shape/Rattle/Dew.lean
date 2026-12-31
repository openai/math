module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Fogbow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Decal

/-!
# Specialization compatibility of perturbed presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A} {m : ℕ}
  {M : Model (Layer.plain S m) A.T} {F : R.Alg}

namespace Airlock

variable (c : r.Airlock A M)

abbrev deck := M.port c.coax.src

abbrev dock := M.gate c.coax.src

def errorMap {X Y : Space R.k} (S : Shape R) (f : X ⟶ Y) :
    X ×ₛ S.inputs ⟶ Y ×ₛ S.inputs :=
  prod.lift (prod.fst .. ≫ f) (prod.snd ..)

/-- At specialization, every old presentation is also perturbed. -/
def dew : c.deck ×ₛ S.inputs ⟶ c.brume.U where
  app x := ⟨((M.spIncl.app (c.dock.app x.1),x.2), c.inlet.app x.1.val.2), by
    let z := c.dock.app x.1
    refine Eq.trans ?_ x.1.val.2.2
    change (M.spIncl.app z, attenuate (R.margin 0 (M.flexBase.app (M.spIncl.app z))) x.2) = _
    rw [M.foyer_zero,R.margin_zero,zero_attenuate]
    exact Prod.ext x.1.2 rfl⟩
  naturality f x := Subtype.ext (Prod.ext (Prod.ext (M.spIncl.naturality ..) rfl) rfl)

lemma dew_square :
    IsPullback c.dew (errorMap S c.dock) c.brume.site (errorMap S M.spIncl) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro F x y hd he
    have h1 : c.dock.app x.1 = c.dock.app y.1 := by have := congrArg Prod.fst he; exact this
    have h2 := congrArg (fun z => c.visitor.app z) hd

    refine Prod.ext (Subtype.ext (Prod.ext h1 (Subtype.ext (Prod.ext ?_ h2)))) ?_
    · exact x.1.2.symm.trans ((congrArg M.spIncl.app h1).trans y.1.2)
    · have := congrArg Prod.snd he; exact this
  · intro F u y h
    change c.site.app u = (M.spIncl.app y.1,y.2) at h
    obtain ⟨a,h1,h2⟩ := c.wake u (by rw [h]; exact M.foyer_zero _)
    rw [h] at h1
    exact ⟨(⟨(y.1,a),h1.symm⟩,y.2), Subtype.ext (Prod.ext h.symm h2), rfl⟩

lemma dew_x (u : c.deck F) (e) :
    c.brume.x.app (c.dew.app (u,e)) = c.coax.x.app u.val.2 :=
  congrArg (fun z => (M.map.app z).2) u.2

lemma dew_y (u : c.deck F) (e) :
    (c.brume.showAt m).app (c.dew.app (u,e)) = c.coax.y.app u.val.2 := rfl

variable (s : M.FlexLift A.N)

lemma sp_lift (x y : M.special.space F) (e : S.inputs F) (a : S.Actor m F) :
    (∃ h, s.lift (M.spIncl.app x) e a h = M.spIncl.app y) ↔
    (∃ b, M.special.gd.Edge b x y ∧ (M.gdSp.arr.app b).actor = a) := by
  constructor
  · rintro ⟨h,eq⟩
    erw [s.special _ _ _ _ (M.foyer_zero x)] at eq
    have arr : ∃ u, M.gd.Edge u (M.spIncl.app x) (M.spIncl.app y) ∧ u.actor = a :=
      ⟨⟨M.spIncl.app x,a,by
        rw [M.input_eq,M.foyer_zero,A.T.input_zero]
        rw [M.foyer_zero,A.T.adjust_at_zero] at h
        exact h⟩,⟨rfl,eq⟩,rfl⟩
    obtain ⟨u,he,ha⟩ := arr
    obtain ⟨b,⟨hb,hg⟩,-⟩ := M.foyer_ff he
    exact ⟨b,hb,by rwa [hg]⟩
  · rintro ⟨b,hb,rfl⟩
    have e' := hb.push M.gdSp
    rcases h : M.gdSp.arr.app b with ⟨z,a,fit⟩
    rw [h] at e'
    have hz : z = M.spIncl.app x := e'.1
    subst z
    have fits : a.Fits (A.T.adjust A.N (M.flexBase.app (M.spIncl.app x)) e) := by
      rw [M.input_eq,M.foyer_zero,A.T.input_zero] at fit
      rwa [M.foyer_zero,A.T.adjust_at_zero]
    exact ⟨fits,(s.special _ _ _ _ (M.foyer_zero x)).trans e'.2⟩

abbrev deckGD := M.foyer c.coax.src

lemma dew_link (x y : c.deck F) (e) (a) :
    c.brume.Link c.brume s (c.dew.app (x,e)) (c.dew.app (y,e)) a ↔
      ∃ b : c.deckGD.arr F, b.left = x ∧ b.right = y ∧
        ((M.embark c.coax.src).arr.app b).val.actor = a := by
  constructor
  · rintro ⟨h,eq⟩
    have h1 := congrArg Prod.fst eq
    obtain ⟨b,hb,h2⟩ := (sp_lift s (c.dock.app x) (c.dock.app y) e a).mp ⟨h,h1⟩
    exact ⟨⟨x,y,b,hb⟩,rfl,rfl,h2⟩
  · rintro ⟨b,rfl,rfl,hb⟩
    obtain ⟨h,eq⟩ := (sp_lift s (c.dock.app b.left) (c.dock.app b.right) e a).mpr
      ⟨b.val,b.edge,hb⟩
    exact ⟨h,Prod.ext eq rfl⟩

lemma dew_right {l} (u : c.deck F) (e) (i : l ≤ (m : ℕ∞)) :
    (c.brume.showAt l).app (c.dew.app (u,e)) =
      (r.dst.forget i).app (c.coax.y.app u.val.2) := by
  rw [← c.dew_y u e, c.brume.showAt_lower]

lemma dew_tag (u : c.deck F) (e) :
    c.brume.q'.app (c.dew.app (u,e)) = 0 := by
  change A.T.adjust A.N (M.flexBase.app (M.spIncl.app _)) e ∘ r.perm.symm = _
  rw [M.foyer_zero,A.T.adjust_at_zero]
  rfl

end Airlock
namespace Beacon

variable [ChartedAPI R.k] {B : Ordnance r.dst} {n : ℕ}
  (b : Beacon o) (ab : r.Match A B) (pos : 1 ≤ n) (ok : n+3 ≤ m)

lemma dew_labels :
    let p := b.roll ab pos ok
    let c := b.air p.one_le
    ∀ (x : p.port F) (e),
      let z := c.dew.app (x,e)
      c.brume.x.app z = p.label.app x ∧
        (c.brume.showAt n).app z = p.label'.app x := by
  intro p c x e
  exact ⟨(c.dew_x x e).trans (p.plank_left x),
    (c.dew_right x e (ENat.natCast_le_natCast.mpr p.ge)).trans (p.plank_right x)⟩

lemma dew_transport :
    let p := b.roll ab pos ok
    let c := b.air p.one_le
    ∀ (a : p.foyer.arr F) (e),
      let x := c.dew.app (a.left,e)
      let y := c.dew.app (a.right,e)
      let i : (n : ℕ∞)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      r.Pitch (c.brume.q'.app x) (Actor.lower i (p.left.arr.app a).actor)
        ((c.brume.showAt (n+1 : ℕ∞)).app x)
        ((c.brume.showAt (n+1 : ℕ∞)).app y)
        (p.right.arr.app a).actor := by
  intro p c a e
  let d := p.board.arr.app a
  have t := (b.tuned ab p.one_le (k := (n : ℕ∞)+1) (by exact_mod_cast ok)).pitch d
  have t0 : c.coax.t.app d.left = (0 : R.Coord F) := p.plank_base a.left
  rw [t0,B.T.input_zero] at t
  have i : (n : ℕ∞)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
  dsimp only
  erw [c.dew_tag, p.right_actor, c.dew_right _ _ i, c.dew_right _ _ i]
  exact t

end Beacon

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
