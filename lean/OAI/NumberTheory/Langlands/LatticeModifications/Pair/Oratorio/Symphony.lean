module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Amplify
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.MistMove

/-!
# Gathering component runs into a cable
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio

open Gauge
open scoped Ac

variable {s : Format}

/-- A sound run. -/
structure Part {v : Venue} (p : Player v s) where
  run : Run p.x
  χ : p.C.triCat → ℝ
  sound : run.Sound χ

variable {I : Type} {g : Gauge I} {v : I → Venue}
  [Serre.Available.{0}]

structure Symphony (x : Orchestra g v s) where
  part (i : I) : Part (x.p i)

namespace Symphony

variable {x : Orchestra g v s} (r : Symphony x)

abbrev run (i : I) := (r.part i).run
abbrev χ (i : I) := (r.part i).χ
lemma sound (i : I) : (r.run i).Sound (r.χ i) := (r.part i).sound

abbrev prog : Program (x.L.wire s.box) := batch (fun i => (r.run i).p)

lemma battery : (tempo g v).bat r.prog.bat :=
  fun i => (r.sound i).battery

abbrev h (i : I) := (r.run i).cable

lemma loc_scale (i) : (r.h i).loc.Scales 1 := (r.sound i).loc
lemma raw_scale (i) : (r.h i).raw.Scales 1 := (r.sound i).raw

abbrev H := g.space (fun i => (r.run i).env)
abbrev loc : AF (g.space x.E) r.H := g.move r.loc_scale
abbrev raw : AF (house v) r.H := g.castMap (fun i => (r.h i).raw)
abbrev here := (x.scope.compare s.box).move r.loc_scale


lemma square {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
    {X Y Z W : ∀ i, E i} {f : ∀ i, Mor (X i) (Y i)} {p : ∀ i, Mor (Y i) (W i)}
    {q : ∀ i, Mor (X i) (Z i)} {b : ∀ i, Mor (Z i) (W i)}
    {m : Mor (g.obj X) (g.obj Y)} (e : m = g.arrow f)
    (h : ∀ i, f i ≫ₐ p i = q i ≫ₐ b i) :
    m ≫ₐ g.arrow p = g.arrow q ≫ₐ g.arrow b := by
  rw [e,← arrow_seq,← arrow_seq]
  exact g.arrow_congr h

def bridge :
    AI ((((tLeft r.prog.bat).seq (tLeft (x.L.wire s.box))).seq x.seed.real).seq r.loc)
      ((tLeft r.prog.wire).seq r.raw) where
  app a := g.iso (fun i => (r.h i).bridge.app (a i))
  natural {a b} f :=
    square (p := fun i => ((r.h i).bridge.app (b i)).hom)
      (q := fun i => ((r.h i).bridge.app (a i)).hom)
      (b := fun i => (r.h i).raw.map ((r.run i).p.wire ◁ₐ f.coord i))
      (g.move_arrow r.loc_scale (fun i =>
        (x.X i).real.map ((x.X i).box ◁ₐ (r.run i).p.bat ◁ₐ f.coord i)))
      (fun i => (r.h i).bridge.natural (f.coord i))

variable [BUP.Law]


structure Relay where
  mu : AF x.C.ac r.H
  cohom : mu.Cohom
  collect : Collect g x.P (fun i => (r.h i).mu) mu
  d : AT ((x.G.eval s.box).seq r.loc) mu
  recipe (A : g.Air x.P) :
    Aspect (r.here.app A) (collect.app A) (d.app A.obj)
      (fun i => (r.h i).d.app (A.component i))

def relay : r.Relay := Classical.choice (by
  obtain ⟨mu,c,⟨a⟩⟩ := Collect.exists_collector (g := g) (P := x.P)
    (fun i => (r.sound i).cohom) (fun i => (r.sound i).bound)
  obtain ⟨d,k⟩ := r.here.carries a (fun i => (r.h i).d)
  exact ⟨⟨mu,c,a,d,k⟩⟩)

@[instance_reducible]
def cable : Cable x.seed r.prog r.H :=
  ⟨r.loc,r.raw,r.relay.mu,r.relay.d,r.bridge⟩

lemma send (a : house v) :
    Aspect (.refl _) (r.relay.collect.app (x.root (r.prog.bat ⊗ₒ a))) (r.cable.send a)
      (fun i => (r.h i).send (a i)) :=
  (Aspect.raw g (fun i => ((r.h i).bridge.app (a i)).inv)).seq
    (((x.patch_recipe s.box (r.prog.bat ⊗ₒ a)).move_raw r.loc_scale).seq
      (r.relay.recipe (x.root (r.prog.bat ⊗ₒ a))))


lemma sub {A : house v} {U : Sb A} {u} (hu : Coords U u) :
    r.cable.raw.sub U = g.sub (fun i => (r.h i).raw.sub (u i)) :=
  g.castSub r.raw_scale hu

lemma kernel : r.cable.Kernel := by
  intro a
  have e : Coords r.prog.cut (fun i => (r.run i).p.cut) :=
    batch_coords (X := x.L.wire s.box) _
  erw [(r.send a).raw_ker,r.sub (e.right a)]
  exact congrArg (fun u => g.sub u) (funext fun i => (r.sound i).kernel (a i))

variable {a : house v} {U : Sb (x.L.wire s.box ⊗ₒ a)}
variable {u : ∀ i, Sb ((x.X i).box ⊗ₒ a i)}

lemma literal (hu : Coords U u) :
    r.cable.literalCut U = g.sub (fun i => (r.h i).literalCut (u i)) :=
  r.sub ((hu.left r.prog.bat).pull (tAssoc _ _ _).hom)

lemma loc_sub {A : house v} {W : Sb A} {w} (hw : Coords W w) :
    (x.seed.real.seq r.cable.loc).sub W =
      g.sub (fun i => ((x.X i).real.seq (r.h i).loc).sub (w i)) := by
  rw [x.good.exact.seq_sub,x.sub hw]
  refine (g.move_sub r.loc_scale (fun i => (x.X i).real.sub (w i))).trans ?_
  exact congrArg (fun u => g.sub u) (funext fun i => ((x.p i).good.scale.exact.seq_sub _ _).symm)


lemma internal (hu : Coords U u) :
    r.cable.internalCut U = g.sub (fun i => (r.h i).internalCut (u i)) := by
  rw [Cable.internalCut,r.loc_sub (hu.amp r.prog.bat)]
  exact (g.sub_push (fun i => ((r.h i).bridge.app (a i)).hom) _).symm

end Symphony
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio
