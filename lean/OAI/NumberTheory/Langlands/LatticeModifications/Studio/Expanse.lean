module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify
public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare

/-! # Seal after enlarging the edge graph; relative presentation lift -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

namespace Studio

variable {ι : Type} (U : Studio ι)

/-- Rechoose the edge quiver of a studio in its displayed interpretation.
Same vertices; covers each native edge with its meaning. -/
structure Expanse (Y : Mint U.heart) where
  feasible : U.test.Feasible Y.metal.C
  edge : U.seed.Obj → U.seed.Obj → Type
  showEdge {i j} : edge i j → ((U.shadow Y).obj i ⟶ (U.shadow Y).obj j)
  includeEdge {i j} : U.seed.edge i j → edge i j
  show_include {i j} (e : U.seed.edge i j) :
    showEdge (includeEdge e) = (U.shadow Y).map e

namespace Expanse

/-- All displayed arrows on generators. -/
def wide (Y : Mint U.heart) (f : U.test.Feasible Y.metal.C) : U.Expanse Y where
  feasible := f
  edge i j := (U.shadow Y).obj i ⟶ (U.shadow Y).obj j
  showEdge e := e
  includeEdge e := (U.shadow Y).map e
  show_include _ := rfl

variable {U} {Y : Mint U.heart} (S : U.Expanse Y)

@[implicit_reducible]
def scene : Scene U.test.cone where
  house := U.test.venue Y.metal.price S.feasible
  seed := ⟨U.seed.Obj,S.edge⟩
  eval := ⟨(U.shadow Y).obj,S.showEdge⟩

def incl : U.seed.Map S.scene.seed := ⟨fun i => i,S.includeEdge⟩


variable (m : Seal.Mode)

abbrev venue := S.scene.sec m

abbrev gen := S.scene.gen m

abbrev see := S.scene.see m

abbrev restricted := (S.gen m).pre S.incl

/-- Presenting the seal at this expanse, relative to positive
identifications of generators implicit in a studio Look. -/
abbrev Frame :=
  (S.gen m).post (S.see m).h ≅ S.scene.eval

variable {S m}

theorem restrict_eq :
    S.scene.eval.pre S.incl = U.shadow Y := by
  change DG.Graph.Rep.mk (U.shadow Y).obj
    (fun e => S.showEdge (S.includeEdge e)) = _
  simp_rw [S.show_include]

def Frame.restrict (x : S.Frame m) :
    (S.restricted m).post (S.see m).h ≅ U.shadow Y :=
  Graph.Rep.isoMk (fun i => Graph.Rep.isoAt x (S.incl.obj i)) fun e =>
    (x.hom.naturality (S.incl.map e)).trans
      (congrArg (_ ≫ ·) (S.show_include e))

@[reassoc]
theorem Frame.lifted (x : S.Frame m) {i j} (e : S.edge i j) :
    (S.see m).h.map ((S.gen m).map e) ≫ x.hom.app j =
      x.hom.app i ≫ S.showEdge e :=
  x.hom.naturality e


abbrev LookFrame (U : Studio ι) (Y : Mint U.heart) (L : Lab ι) (k : Seal.Mode) :=
  ((U.stage L).gen k).post (U.look Y L k).h ≅ U.shadow Y

variable (S m)

def enter (L : Lab ι) (k : Seal.Mode) :
    ((U.stage L).sec k).C ⟶ (S.venue m).C :=
  (U.stage L).go k (S.venue m).P.price (S.restricted m)

abbrev Pass (L : Lab ι) (k : Seal.Mode) :=
  ((U.stage L).gen k).post (S.enter m L k).h ≅ S.restricted m

/-- Earned claims at an expanse. -/
structure Earned (L : Lab ι) (b : ℕ) (r : ℝ) : Prop where
  ready : S.scene.Ready
  spec : (S.scene.seal m).Spec m
  tiny : S.scene.Tiny m
  bench : (S.venue m).P.Bench b
  display : (S.venue m).Passport S.scene.house (.id ι) 1 (S.see m)
  faithful (i j) :
    Function.Injective ((S.see m).h.map (X := (S.gen m).obj i) (Y := (S.gen m).obj j))
  frame : Nonempty (S.Frame m)
  pass ⦃k⦄ : k ≤ m → Nonempty (S.Pass m L k)
  passport ⦃k⦄ : k ≤ m →
    ((U.stage L).sec k).Passport (S.venue m) (.id ι) r (S.enter m L k)
  eval ⦃k⦄ : k ≤ m → S.enter m L k ≫ S.see m = U.look Y L k
  look (k) : Nonempty (LookFrame U Y L k)
  align ⦃k⦄ : k ≤ m →
    ∀ (x : S.Frame m) (w : S.Pass m L k) (t : LookFrame U Y L k),
      ∃ i : (S.enter m L k).h ⋙ (S.see m).h ≅ (U.look Y L k).h,
        ∀ j, i.hom.app (((U.stage L).gen k).obj j) ≫ t.hom.app j =
          (S.see m).h.map (w.hom.app j) ≫ x.hom.app (S.incl.obj j)

end Expanse
end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
