module

public import OAI.NumberTheory.Langlands.AG.BlowupAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.KiteSignal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteDawn

/-! # Signaling at cargo -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space QC Wing
variable {R : Roster} {S : Shape R} {T : Trait S} {n : ℕ+} {l : ℕ}
    {ι : Type} [Finite ι]

lemma Model.plain_olive (M : Model (Layer.plain S l) T) :
    M.spIncl ≫ M.map = M.special.base ≫ S.olive l :=
  Space.hom_ext fun _ x => x.2.trans (Prod.ext x.1.2.2 rfl)

namespace Kite
open perfection
variable {K : Kite S ι l} {A : R.Alg}

def chord (K : Kite S ι l) : (mast (S.atlas l) ι).Sec where
  eval x i := (K.base.x i).eval ((S.page l).app x)
  naturality φ e := funext fun i => ((K.base.x i).pull (S.page l)).naturality φ e

namespace Cargo
variable {u : K.Cargo T n}

structure BeamKit (u : K.Cargo T n) where
  d : Canopy u.e (Option ι)
  same : d.coords.Same K.F.v
  cost (i) : d.cost i = (K.F.w.x i).pull u.M.map

namespace BeamKit

omit [Finite ι] in
lemma available [StampAPI] (u : K.Cargo T n) : Nonempty u.BeamKit := by
  have h : Dense u.e.ideal.good := by rw [u.ideal]; exact u.blowup.dense
  obtain ⟨d,e,f⟩ := Canopy.carry K.F.v K.F.stamp.e
    (s := u.e) (u.e.stamp.regular u.blowup.domain.blowTest h)
    (K.F.ideal_stamp.trans u.ideal.symm)
  exact ⟨d,e,fun i => (f i).trans (K.F.fac i)⟩


variable (b : u.BeamKit)

abbrev sp : Canopy u.cloak.coverCharge (Option ι) := b.d.pull u.M.gdSp

lemma q_spur (y : u.Q.space A) :
    b.sp.coords.spur (u.rq.app y) =
      (Coords.univ _ _).spur ((proj R.p _).app y) := by
  have h := b.same.pull (u.rq ≫ u.M.spIncl)
  have e := u.rq_sp
  erw [show K.F.v.pull _ = _ from (congrArg K.F.v.pull e).trans K.F.rq_v] at h
  exact h.spur y

omit [Finite ι] in
lemma s_same : (b.sp.coords.pull u.rs).Same
    (K.base.v.pull (proj R.p _)).pad :=
  (b.same.pull (u.rs ≫ u.M.spIncl)).trans (by
    rw [u.rs_sp]
    exact K.F.rs_v)

lemma s_none (y : u.S.space A) (v) : b.sp.north.app (u.rs.app y) v = 0 := by
  have e := congrArg (·.eval y) (b.s_same.symm.eq_zero (i:=none) rfl)
  exact (congrArg (happ v) e).trans (map_zero _)


omit [Finite ι] in
private lemma deck {Z : Space R.k} (f : Z ⟶ S.table l) (y : Z.perfection R.p A) :
    (S.page l).app ((f.perfection R.p ≫ inv (S.script l)).app y) =
      f.app ((proj R.p _).app y) := by
  rw [← Space.comp_app,← Space.comp_app,← S.script_proj,Category.assoc,IsIso.inv_hom_id_assoc,
    Space.Hom.perfection_proj]

omit [Finite ι] in
lemma page_inj [PerfectRing A R.p] :
    Function.Injective ((S.page l).app (A := A)) := by
  rw [← S.script_proj]
  exact (proj_bijective R.p).1.comp ((Space.mono_iff_injective (S.script _)).mp inferInstance A)

lemma mecca [PerfectRing A R.p] (x : S.atlas l A) (hx : K.chord.eval x = 0) :
    ∃! y, u.C.map.app y = x := by
  let w : K.base.C A := ⟨_,(K.base.mem_C _).mpr (congrFun hx)⟩
  obtain ⟨y,e⟩ := (proj_bijective R.p).2 w
  refine ⟨y,page_inj ((deck K.base.c y).trans (congrArg _ e)),fun z hz => ?_⟩
  exact (proj_bijective R.p).1 (Subtype.ext
    (((deck K.base.c z).symm.trans (congrArg _ hz)).trans (congrArg Subtype.val e.symm)))


lemma sample [Nonempty ι] {k : Type} [Field k] [Algebra R.k k] [PerfectRing k R.p]
    (x : S.atlas l (CommAlgCat.of R.k k)) (hx : K.chord.eval x = 0) (w : ι → k) :
    ∃ y v, u.S.map.app y = x ∧ b.sp.east.app (u.rs.app y) v = w := by
  let z : K.base.C (CommAlgCat.of R.k k) := ⟨_,(K.base.mem_C _).mpr (congrFun hx)⟩
  obtain ⟨d,t,hd,ht⟩ := Coords.vector_any z w
  obtain ⟨y,e⟩ := (proj_bijective R.p).2 (K.base.ds.app d)
  have same : b.sp.coords.spur (u.rs.app y) =
      (Coords.univ _ _).pad.spur d :=
    ((b.s_same.trans (K.base.v.pad_pull _).symm).spur y).trans
      (show (K.base.v.pad).spur ((proj R.p _).app y) = (Coords.univ _ _).pad.spur d by
        rw [e]
        exact (K.base.v.pad_pull _).spur d)
  have m : (Coords.univ _ _).pad.spar.app d t ∈ (b.sp.coords.spur (u.rs.app y)).sub := by
    rw [same]
    exact ⟨t,rfl⟩
  obtain ⟨v,hv⟩ := m
  refine ⟨y,v, page_inj ((deck _ y).trans ?_),
    (congrArg (fun q : Option ι → k => q ∘ some) hv).trans ht⟩
  rw [e]
  exact congrArg (fun z : K.base.C _ => z.val) hd


lemma spokes [PerfectRing A R.p] (z : u.C.space A) (l : Subline A (Option ι → A)) :
    ∃! y, u.hinge.p.app y = z ∧ b.sp.coords.spur (u.rq.app y) = l := by
  let p : u.C.space ⟶ K.base.C := proj R.p _
  let q : u.Q.space ⟶ K.base.Q := proj R.p _
  have base (y : u.Q.space A) : p.app (u.hinge.p.app y) = (q.app y).base :=
    congrArg (·.app y) (K.base.q.perfection_proj R.p)
  obtain ⟨t,⟨zt,st⟩,un⟩ := Coords.univ_spur (p.app z) l
  obtain ⟨y,e⟩ := (proj_bijective R.p).2 t
  change q.app y = t at e
  subst t
  refine ⟨y,⟨(proj_bijective R.p).1 ((base y).trans zt), (b.q_spur y).trans st⟩,?_⟩
  rintro t ⟨rfl,s⟩
  exact (proj_bijective R.p).1 (un _ ⟨(base t).symm,(b.q_spur _).symm.trans s⟩)


lemma paid (g : K.Good T n) (y : u.M.special.space A) :
    b.sp.east.app y (u.cloak.coverCharge.ticket.eval y) =
      K.chord.eval (u.M.special.base.app y) := by
  have e : K.F.π.app (u.M.spIncl.app y) =
      K.F.sp.app ((S.script l).app (u.M.special.base.app y)) := by
    erw [g.flam,Shape.flam, ← Space.comp_app (S.script l),IsIso.hom_inv_id_assoc]
    exact congrArg (·.app y) u.M.plain_olive
  funext i
  change (b.d.cost _).eval (u.M.spIncl.app y) =
    (K.base.x i).eval ((S.page l).app _)
  rw [b.cost, Sec.eval_pull]
  erw [e,← Sec.eval_pull, K.F.some_sp]
  rw [← S.script_proj]; rfl

def display [Nonempty ι] (g : K.Good T n) : Cloak.Display u.hinge K.chord where
  d := b.sp
  paid _ := b.paid g
  strict _ := b.s_none
  sample := b.sample
  base := rfl
  zero A _ y := by
    funext i
    change (K.base.x i).eval ((S.page l).app _) = 0
    erw [deck]
    exact congrArg (·.eval ((proj R.p K.base.C).app y)) (K.base.x_c i)
  center _ _ := mecca (u := u)
  spokes _ _ := b.spokes

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Cargo.BeamKit
