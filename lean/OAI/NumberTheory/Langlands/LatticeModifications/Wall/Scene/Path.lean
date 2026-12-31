module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.MerTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc

/-!
# Meromorphic arcs

A meromorphic framed family with actual strings pointwise; these are
necessarily unique. Works over a general strict affinoid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (C : Scene S F)
  (A : Type) [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

structure Path where
  tune : C.MerTune (F.perf A)
  strings : (A →ₐ[F.K] F.K) → C.Strings
  match_strings (z) (i) : (strings z i).map (C.toMer F.osc i) = ((tune.map (F.eval z)) i).string

variable {C A}
  {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

namespace Path

@[ext] lemma ext {x y : C.Path A} (h : x.tune = y.tune) : x = y := by
  have : x.strings = y.strings := by
    funext z i
    suffices (x.strings z i).map (C.toMer F.osc i) = (y.strings z i).map (C.toMer F.osc i) from
      Tags.String.map_toMer_injective _ _ this
    rw [match_strings, match_strings, h]
  cases x; cases y; congr

variable (x : C.Path A)

def evalTune (z : A →ₐ[F.K] F.K) : C.MerTune F.osc := x.tune.map (F.eval z)

def map (f : A →ₐ[F.K] B) : C.Path B where
  tune := x.tune.map (F.mapPerf f)
  strings z := x.strings (z.comp f)
  match_strings z i := by rw [match_strings, ← MerTune.map_comp, F.eval_mapPerf]

variable (f : A →ₐ[F.K] B)

lemma tune_map : (x.map f).tune = x.tune.map (F.mapPerf f) := rfl

@[simp] lemma strings_map (z) : (x.map f).strings z = x.strings (z.comp f) := rfl

@[simp] lemma evalTune_map (z) : (x.map f).evalTune z = x.evalTune (z.comp f) := by
  rw [evalTune, tune_map, ← MerTune.map_comp, F.eval_mapPerf]; rfl

end Path

namespace Tune

def path (u : C.Tune (F.perf A)) : C.Path A where
  tune := u.mer
  strings z := (u.map (F.eval z)).toFramed.strings
  match_strings z i := by
    rw [← mer_map]
    exact (Tags.Framed.map_string _ _).symm

lemma path_map (u : C.Tune (F.perf A)) (f : A →ₐ[F.K] B) :
    (u.map (F.mapPerf f)).path = u.path.map f :=
  Path.ext (u.mer_map _)

end Tune

namespace FlatArc

def path (a : C.FlatArc A) := a.tune.path

lemma tune_path (a : C.FlatArc A) : a.path.tune = a.tune.mer := rfl
@[simp] lemma strings_path (a : C.FlatArc A) : a.path.strings = a.strings := rfl
@[simp] lemma evalTune_path (a : C.FlatArc A) (z) :
    a.path.evalTune z = (a.evalTune z).mer :=
  (a.tune.mer_map _).symm

lemma path_map (a : C.FlatArc A) (f : A →ₐ[F.K] B) :
    (a.map f).path = a.path.map f :=
  a.tune.path_map f

end FlatArc
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
