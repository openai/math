module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Adapt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Radiant

/-!
# Vertical lines following the adapted motion
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed

section

variable {G : Ground} {X : Job G} {a : Link X}

structure Costume (a : Link X) (L : VLine X.param) where
  iso : (L.line.val.pull a.src).sheaf ≅ (L.line.val.pull a.dst).sheaf
  frame {A} (z : a.space A) (h h') :
    iso.hom.app z (L.frame (a.src.app z) h).vec = (L.frame (a.dst.app z) h').vec

lemma costume [LinkAPI G] (hx : X.Clean) (j : a.Joint) (L : VLine X.param) :
    Nonempty (Costume a L) := by
  have e := j.agree hx L.div
  erw [VDiv.barePull,VDiv.barePull,VDiv.pull_div,VDiv.pull_div,VLine.div_eq_iff] at e
  obtain ⟨i,hi⟩ := e
  exact ⟨⟨(EQC.forget _).mapIso i, fun z h _ => hi z h⟩⟩

variable {L : VLine X.param} (c : Costume a L)

def Costume.act {A} (z : a.space A) {x y}
    (e : a.src.app z = x) (e' : a.dst.app z = y) :
    L.line.val.sheaf.obj x →ₗ[A] L.line.val.sheaf.obj y :=
  e ▸ e' ▸ c.iso.hom.appL z

lemma Costume.act_congr {A} {z z' : a.space A} {x y : X.space A} {e e' f f'}
    (h : z = z') :
    c.act (x := x) (y := y) z e e' = c.act z' f f' := by
  cases h
  rfl

end

namespace Program

variable {Y : O.job.Lift} {m : ℕ} (p : Program T N Y m)

abbrev link := (vane T N Y m).link p.dst

variable [LiftAPI R.toGround] {L : VLine Y.job.param} (c : Costume p.link L)
  (u v : Tag T N)

def breeze : Breeze (M := (p.play u).farm) L where
  iso := (QC.pull (p.via u)).mapIso c.iso
  frame a h h' := c.frame ((p.via u).app a) h h'

lemma breeze_act {A} {x y : Y.space A} {a}
    (e : (p.play u).gd.Edge a x y) :
    (p.breeze c u).act e = c.act ((p.via u).app a) e.src e.tgt := by
  obtain ⟨rfl,rfl⟩ := e
  rfl

variable [ChartDimAPI R.k] (mild : ∀ w, (p.play w).farm.Climate)

abbrev clothed : VLine (p.play u).farm.param :=
  (p.breeze c u).vertical (mild u)

abbrev restricted : ELine (p.finale u).gd :=
  (p.clothed c u mild).line.pull (p.play u).gdSp

def behavior {A} {x y : set Y A} {a : part Y A}
    (e : (p.finale u).gd.Edge a x y) :
    L.line.val.sheaf.obj x.1.1 →ₗ[A] L.line.val.sheaf.obj y.1.1 :=
  (p.restricted c u mild).sheaf.act e

lemma style {A} {x y : set Y A} {a : part Y A}
    (e : (p.finale u).gd.Edge a x y) :
    p.behavior c u mild e =
      c.act ((p.cue u).app a)
        (e.push (p.play u).gdSp).src (e.push (p.play u).gdSp).tgt :=
  p.breeze_act c u (e.push (p.play u).gdSp)

abbrev turning : GD.Map (p.finale u).gd (p.finale v).gd (𝟙 _) :=
  (p.equiv u v).map

lemma turn {A} {x y : set Y A} {a : part Y A}
    (e : (p.finale u).gd.Edge a x y) :
    p.behavior c u mild e =
      p.behavior c v mild (x := x) (y := y) (e.push (p.turning u v)) := by
  erw [style,style]
  apply Costume.act_congr
  have h : (p.turning u v).arr.app a = a := p.arr u v a
  rw [h]
  exact p.cue_same u v a

def twin :
    (p.restricted c u mild).sheaf ≅ ((p.restricted c v mild).pull (p.turning u v)).sheaf :=
  EQC.mkIso
    (Iso.refl (L.line.val.pull (pb.fst Y.map O.spIncl)).sheaf)
    (fun e z => DFunLike.congr_fun (p.turn c u v mild e) z)

lemma invariant :
    EPicR.pull (p.swap u v).gdMap
      (EPicR.cls ((p.clothed c v mild).line.pull (p.play v).gdSp)) =
      EPicR.cls ((p.clothed c u mild).line.pull (p.play u).gdSp) := by
  rw [EPicR.pull_cls]
  exact (congrArg RealCoeff.of (ELine.cls_eq (p.twin c u v mild))).symm

lemma bare_clothed :
    VDiv.bare (p.clothed c u mild).div = L.div :=
  (p.breeze c u).bare (mild u)

end Program
end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
