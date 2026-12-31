module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RattleRoofBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.RattleRoofGlaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Coax.Shell

/-!
# Filling the shell by a dipped section
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

private lemma extend_fleck {k : Type} [CommRing k] {X : Space k} (P : QC X)
    (R : ∀ ⦃A⦄ (x : X A), P.obj x → Prop) (hx : IsAffine X)
    (map : ∀ ⦃A B x y v⦄ (f : A ⟶ B) (h : X.map f x = y), R x v → R y (P.map f h v))
    (get : ∀ ⦃A⦄ (x : X A), IsChart x → ∃ v, R x v) :
    ∃ s : P.Sec, ∀ ⦃A⦄ (x : X A), R x (s.eval x) := by
  obtain ⟨A,⟨e⟩⟩ := hx
  let x := e.hom.app (𝟙 A)
  have he (B) (f : A ⟶ B) : X.map f x = e.hom.app f :=
    (e.hom.naturality f (𝟙 _)).symm.trans (congrArg e.hom.app (Category.id_comp f))
  have hx : IsChart x := by
    have g : ofPoint x = e.hom := by ext B f; exact he B f
    show OpenImm _
    rw [g]
    exact OpenImm.of_isIso _
  have h (B) (y : X B) : X.map (e.inv.app y) x = y :=
    (he ..).trans (congrArg (·.app y) e.inv_hom_id)
  obtain ⟨v,r⟩ := get x hx
  refine ⟨⟨fun y => P.map _ (h _ y) v,?_⟩,fun _ y => map _ (h _ y) r⟩
  rintro B C y _ f rfl
  erw [P.map_map]
  congr 1
  exact (e.inv.naturality f y).symm

namespace Shape.Rattle.Beacon

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A} {m : ℕ}
  (b : Beacon o) (h : 1 ≤ m) (z : r.Hot) (d : z.a.Mode)

abbrev loft := (b.air h).coax

def gilt (e : EStamp b.M.gd) : EStamp (b.loft h).g :=
  (e.pull (b.M.spool_equivariant h).map).pull
    ((b.M.spool h).gd.restrictMap (b.loft h).src)

set_option backward.isDefEq.respectTransparency.types false in
lemma lit {F} (x : (b.loft h).U F) (reg : IsRegular (show R.Coord F from (b.loft h).t.app x)) :
    r.Pitched z.h (A.T.input.app ((b.loft h).t.app x)) (o.peg z ((b.loft h).t.app x)) := by
  have k := (b.good h).kindled ((b.air h).inlet.app x)
  rw [(b.air h).inlet_t,(b.air h).inlet_error] at k
  simpa only [Trait.nudge_zero] using b.sound.valid.pitched z k reg

lemma at_light {F : R.Alg} [PerfectRing F R.p] (x : (b.loft h).U F)
    (reg : IsRegular (show R.Coord F from (b.loft h).t.app x))
    (reg' : IsRegular (core.proj R.p _ ((b.loft h).t.app x))) :
    ∃ w, Lustre (s := x) z.h d (b.gilt h (b.toFuel.pulp z d))
      (by exact_mod_cast h : (1:ℕ∞) ≤ m)
      (o.peg z ((b.loft h).t.app x)) (A.T.input.app ((b.loft h).t.app x))
      ((b.loft h).x.app x) ((b.loft h).y.app x) w := by
  let c := b.air h
  let s := (b.loft h).src.app x
  let a := (b.M.spoolMap h).map.app s
  let u := c.inlet.app x
  have y := (b.good h).inlet_x x
  have pin : ((b.coal z).u.ideal.val a).IsPrincipal := by
    have pin := (b.good h).pin u z
    rw [c.inlet_t] at pin
    rw [b.sound.val z s _ y]
    exact pin
  obtain ⟨_,eq⟩ := pin.principal
  obtain ⟨_,cleft⟩ := (b.coal z).exists_cleft eq
  have t_eq : b.M.flexBase.app a = (b.loft h).t.app x :=
    b.M.reindex_base_app _ _ _
  have ex : (b.M.map.app a).2 = (S.forget le_top).app (c.x.app u) := by
    have sq := congrArg (fun q => (q.app s).2) (b.M.spool_square h).w
    refine sq.trans ?_
    exact (congrArg ((S.forget (show (1:ℕ∞) ≤ m by exact_mod_cast h)).app) y.symm).trans
      (forget_forget ..)

  obtain ⟨i,j,rfl,rfl,mul,cen⟩ := b.sound.glaze z a t_eq _ ex cleft
  obtain ⟨w,dip⟩ := exists_dip d (b.lit h z x reg)
    ((b.good h).inlet_joins x) mul cen
  have ra : IsRegular (b.M.param.val a) := by
    change IsRegular (core.proj R.p _ (b.M.flexBase.app _))
    rw [t_eq]
    exact reg'
  obtain ⟨frame,e⟩ := cleft.frame_ink ra d.dyad
  refine ⟨_,i,j,w,⟨frame.coeffL⟩,mul,?_,?_,rfl⟩
  · rw [← y]
    exact dip.forget _ _
  · rw [d.dye_eq mul]
    change _ = (core.proj R.p _).hom _
    rw [map_mul,map_pow,map_pow]
    exact e

lemma shell [ChartedAPI R.k] :
    ∃ w, (b.loft h).Shell (by exact_mod_cast h) o z d
      (b.gilt h (b.toFuel.pulp z d)) w := by
  let c := b.loft h
  let e := b.gilt h (b.toFuel.pulp z d)
  have v := (b.room h).valid
  obtain ⟨hc,ho⟩ := (b.reeds h).blows.on v.charted
  refine Exists.imp ?_ (extend_fleck e.L.val.sheaf (fun _ x => Lustre z.h d e
    (by exact_mod_cast h) (o.peg z (c.t.app x)) (A.T.input.app (c.t.app x))
    (c.x.app x) (c.y.app x)) (b.reeds h).affine ?_ ?_)
  · intro w g
    exact ⟨fun x => g x,b.lit h z⟩
  · rintro F G x _ v f rfl g
    erw [Hom.naturality,Hom.naturality,Hom.naturality,Hom.naturality,← o.map_peg]
    exact g.map f rfl
  · intro F x hx
    have := Model.roof_perfect R hc hx
    exact b.at_light h z d x (v.roof_regular_t hc ho hx) (v.roof_regular hc ho hx)

end Shape.Rattle.Beacon

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
