module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.Price.Compare

/-! # Seeing probe pencils -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

open _root_.CategoryTheory Probe
variable {g : Focus O} {d : ℕ}


structure Clear (g : Focus O) (d : ℕ) : Prop where
  valid : O.fol.studio.Valid O.L d
  sharp : g.Sharp

namespace Focus
variable (g)

/-- Coefficient price. -/
abbrev price : {p : Price g.gauge.ink.metal.C.triCat // p.Complete} :=
  ⟨_,g.ready.tails.metal.complete⟩

variable [CanvasLaw] {σ : Type} [Fintype σ] {n : σ → ℕ}
variable {s : Lab.Stencil σ O.ι} (p : O.fol.studio.test.Pencil n s)

abbrev screen := g.gauge.look.h ⋙ (p.light g.gauge.ink.metal).h

variable {g}

lemma lights (v : Clear g d) {w} (hw : w ∈ Probe.upper) (hz : s.route w ∈ O.L.tube) :
    (O.venue.P.price (s.route w)).Display (Probe.price n g.price w) (g.screen p) := by
  have y : g.gauge.ink.Good 1 :=
    g.ready.tails.toGood.withView v.sharp.scale
  have h := DMap.shows_one.mp ((v.valid.look O.c y).shows hz)
  exact h.trans ((p.display v.valid.rich g.price hw (v.valid.inside hz)).of_iso
    (p.light_h _).symm)


variable (g)
abbrev atLine (l : Line ℚ n) :=
  g.screen p ⋙ (panel ℚ n g.gauge.ink.metal.C).obj l

def film (l : Line ℚ n) :
    g.gauge.atEye (p.f.obj l) ≅ g.atLine p l :=
  Functor.isoWhiskerLeft g.gauge.look.h
    (Functor.isoWhiskerRight (p.light_iso _).symm ((evaluation ..).obj l))

local instance (x : σ → ℚ) : (g.atLine p (bundle n x)).Additive := by
  have : ((panel ℚ n g.gauge.ink.metal.C).obj (bundle n x)).Additive :=
    (eval_exact ..).additive
  unfold atLine
  infer_instance

def glass (x : σ → ℚ) :
    AI (g.Γ (p.f.obj (bundle n x))) ((acFunctor (g.atLine p (bundle n x))).seq g.gauge.Y.H0) :=
  AI.post
    (F := acFunctor (g.gauge.atEye (p.f.obj (bundle n x))))
    (G := acFunctor (g.atLine p (bundle n x)))
    { app := fun X => acIso ((g.film p (bundle n x)).app X)
      natural := fun a => (g.film p (bundle n x)).hom.naturality a }
    g.gauge.Y.H0



omit [CanvasLaw] [Serre.Available] [Db.Law] in
private lemma appSquare {D : DGCat.{0}} [Stable D] {E : Ac}
    (H : AF D.triCat.ac E) {A : Type} [SmallCategory A] {P Q : A ⥤ D.Obj}
    (u : P ⟶ Q) {i j} (a : i ⟶ j) :
    H.map (P.map a) ≫ₐ H.map (u.app j) = H.map (u.app i) ≫ₐ H.map (Q.map a) := by
  erw [← AF.map_seq,← AF.map_seq]
  exact congrArg H.map (u.naturality a)

lemma glass_ray {x y : σ → ℚ} (a : bundle n x ⟶ bundle n y) (X) :
    (g.gauge.beam (p.f.map a)).app X ≫ₐ ((g.glass p y).app X).hom =
      ((g.glass p x).app X).hom ≫ₐ g.gauge.Y.H0.map
        (((panel ℚ n g.gauge.ink.metal.C).map a).app ((g.screen p).obj X)) :=
  appSquare g.gauge.Y.H0 ((p.light_iso _).inv.app (g.gauge.look.h.obj X)) a

end Focus

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
