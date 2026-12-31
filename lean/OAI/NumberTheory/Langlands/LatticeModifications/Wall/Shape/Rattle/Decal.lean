module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Varnish

/-!
# The Beacon roll is varnished
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ} {F : R.Alg}

namespace Roll

variable {M : Model (Layer.plain S 1) A.T}
  (p : r.Roll A M B m n)

abbrev plank : p.port ⟶ p.U := pb.snd ..

abbrev board := p.spool.embark p.src

lemma left_actor (a : p.foyer.arr F) :
    (p.left.arr.app a).actor = (p.board.arr.app a).val.actor := rfl

lemma right_actor (a : p.foyer.arr F) :
    (p.right.arr.app a).actor = (p.arch.map.arr.app (p.board.arr.app a)).actor :=
  (Actor.lower_refl _).trans (p.arch.sp_actor a)

lemma plank_base (x : p.port F) :
    p.spool.flexBase.app (p.src.app (p.plank.app x)) = (0 : R.Coord F) :=
  (congrArg p.spool.flexBase.app x.property.symm).trans (Model.foyer_zero ..)

lemma plank_left (x : p.port F) :
    (p.spool.map.app (p.src.app (p.plank.app x))).2 = p.label.app x :=
  (congrArg (fun u => (p.spool.map.app u).2) x.property.symm).trans
    (congrArg Prod.snd x.val.1.property)

lemma plank_right (x : p.port F) :
    (p.arch.tgt.app (p.plank.app x)).2 = p.label'.app x := rfl

private lemma down_same {f g : p.port ⟶ M.space}
    (u : GD.Map p.foyer M.gd f) (v : GD.Map p.foyer M.gd g)
    (base : f = g) (actor : ∀ {F} (a : p.foyer.arr F),
      (u.arr.app a).actor = (v.arr.app a).actor) (e : EStamp M.gd) :
    e.pull u = e.pull v := by
  subst g
  have h : u.arr = v.arr := by
    ext F a : 1
    exact Reframe.Arrow.ext ((u.src a).trans (v.src a).symm) (actor a)
  cases u
  cases v
  cases h
  rfl

lemma dot_eq (e : EStamp M.gd) :
    p.dot e =
      ((e.pull p.back_equivariant.map).pull (p.spool.gd.restrictMap p.src)).pull p.board := by
  refine p.down_same ((p.berth.trans p.back.special.gdMap).trans M.gdSp)
    ((p.board.trans (p.spool.gd.restrictMap p.src)).trans p.back_equivariant.map)
    ?_ ?_ e
  · rw [Category.assoc,p.back.comm,←Category.assoc]
    exact congrArg (· ≫ p.back.map) (pb.condition ..)
  · intro F a
    change Actor.lower _ (Actor.lower _ a.val.actor) =
      Actor.lower _ (Actor.lower _ a.val.actor)
    rw [Actor.lower_lower,Actor.lower_lower]

end Roll
namespace Beacon

variable {o : r.Spark A} [ChartedAPI R.k]
  (b : Beacon o) (ab : r.Match A B) (pos : 1 ≤ n) (ok : n+3 ≤ m)

lemma echoes : (b.roll ab pos ok).Echoes := by
  let p := b.roll ab pos ok
  let h := p.one_le
  let c := b.loft h
  let t := b.tuned ab h (k := n+1) (by exact_mod_cast ok)
  change p.Echoes
  constructor
  · intro F x
    let u := p.plank.app x
    have zero : A.T.input.app (c.t.app u) = 0 := by
      rw [show c.t.app u = _ from p.plank_base x,A.T.input_zero]
    have j := (b.good h).inlet_joins u
    rw [zero] at j
    refine ⟨_,_, ((b.good h).inlet_x u).trans (p.plank_left _),?_,j⟩
    exact ((forget_forget _ le_top (by exact_mod_cast p.ge : (n:ℕ∞) ≤ m)).symm).trans
      (p.plank_right _)
  · intro F a
    rw [p.left_actor,p.right_actor]
    have i : min (m:ℕ∞) n ≤ n := min_le_right _ _
    have g := (t.send_thrum le_rfl (p.board.arr.app a)).1.lower i
    erw [Actor.lower_lower] at g
    exact g

variable (extra : R.n + 3 ≤ m)

include extra in
lemma varnish (z : r.Hot) (d : z.a.Mode) :
    let p := b.roll ab pos ok
    p.Varnish z d (p.dot (b.pulp z d)) := by
  intro p
  let h := p.one_le
  let c := b.loft h
  let t := b.tuned ab h (k := n+1) (by exact_mod_cast ok)
  obtain ⟨w,s⟩ := b.shell h z d
  let e := b.gilt h (b.pulp z d)
  rw [Roll.dot_eq]
  change (e.pull p.board).Color _ _
  have ves {F} (x : p.port F) :
      Function.Bijective (fun a : F => a • w.eval (p.plank.app x)) ∧
        (e.e.hom.app _ (w.eval (p.plank.app x)) : F) = p.pigment z d x := by
    let u := p.plank.app x
    have zero : A.T.input.app (c.t.app u) = 0 := by
      rw [show c.t.app u = _ from p.plank_base x,A.T.input_zero]
    have L := (s.shine u).forget le_rfl p.one
    have l : c.x.app u = p.label.app x := p.plank_left x
    have rGT : (r.dst.forget p.one).app (c.y.app u) = p.chip'.app x :=
      ((forget_forget _ (by exact_mod_cast p.ge : (n:ℕ∞) ≤ m) p.one').symm).trans
        (congrArg (r.dst.forget p.one').app (p.plank_right x))
    rw [zero,l,rGT] at L
    have proj (q : z.a.Mode) : core.proj R.p F ((0 : S.inputs F) (q.panel z.h)) = 0 :=
      map_zero (core.proj R.p F).hom
    obtain ⟨j,f⟩ := L.dab (proj d)

    refine ⟨j,f.trans ?_⟩
    have zl : R.res₁ F (S.tags 1 0 (r.left z.h)) = 0 :=
      panel_res_zero le_rfl (proj (.left z.a.x.factor false))
    have zr : R.res₁ F (S.tags 1 0 (r.right z.h)) = 0 :=
      panel_res_zero le_rfl (proj .dab)
    change R.res₁ F (d.bead ..) = _
    rw [← d.bead_map,zl,zr]
    rfl
  refine ⟨w.pull p.plank,fun x => (ves x).1,fun x => (ves x).2,?_⟩
  intro F x y a g
  rcases g with ⟨rfl,rfl⟩
  let a' := p.board.arr.app a
  let v := ((p.oil z d).unit a).unit
  let v' := ((p.oil' z d).unit a).unit
  let num := d.src v v'
  let den := d.dst v v'
  have vl : (v : F) = oldTone z.h d (Actor.lower p.one a'.val.actor) :=
    congrArg (fun g => oldTone z.h d (Actor.lower p.one g)) (p.left_actor a)
  have vr : (v' : F) = newTone z.h d (Actor.lower p.one' (t.send le_rfl a')) :=
    congrArg (fun g => newTone z.h d (Actor.lower p.one' g)) (p.right_actor a)
  have edge : c.g.Edge a' a'.left a'.right := ⟨rfl,rfl⟩
  have act : (den : F) • e.L.sheaf.act edge (w.eval a'.left) =
      (num : F) • w.eval a'.right := by
    have nd : (den : F) = d.dst (v : F) (v' : F) := by
      unfold den TipData.Mode.dst
      split <;> rfl
    have nn : (num : F) = d.src (v : F) (v' : F) := by
      unfold num TipData.Mode.src
      split <;> rfl
    rw [nd,nn,vl,vr]
    exact s.shade (b.room h).toHall (b.reeds h) t le_rfl p.one'
      (l := max ((n:ℕ∞)+1) (1 + R.n)) (le_max_left ..) (le_max_right ..) (by
        rcases max_choice ((n:ℕ∞)+1) (1 + R.n) with k|k <;> rw [k]
        · exact_mod_cast ok
        · exact_mod_cast (show 1+R.n+2 ≤ m by omega))
      a' (p.plank_base a.left)

  change e.L.sheaf.act edge (w.eval a'.left) = ((num / den : Fˣ) : F) • w.eval a'.right
  rw [div_eq_mul_inv,mul_comm,Units.val_mul,← smul_smul,← act,
    smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end Beacon

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
