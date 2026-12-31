module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear
public import OAI.AlgebraicGeometry.Langlands.Ban

/-!
# Constant-reduction arcs

Purely framed data over the uniform perfection of a nonempty strict
affinoid algebra. Uniform positive depth of variation, not just
entrywise closeness of residue frames. Also applicable on affinoids
of higher dimension (curvature tested through curves).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

variable {G : Ground}

namespace FieldOver

variable (F : FieldOver G)
  (A : Type) [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

def perf : Osc F :=
  letI : Algebra G.k (Ban F.K A) := Algebra.compHom _ (algebraMap G.k F.K)
  { B := Ban F.K A
    tower := IsScalarTower.of_algebraMap_eq' rfl }

variable {A}

def eval (x : A →ₐ[F.K] F.K) : Osc.Hom (F.perf A) F.osc where
  app := Ban.eval x
  bound := Ban.norm_eval_le x

variable {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

def mapPerf (f : A →ₐ[F.K] B) : Osc.Hom (F.perf A) (F.perf B) where
  app := Ban.map f
  bound := Ban.norm_map_le f

lemma eval_mapPerf (x : B →ₐ[F.K] F.K) (f : A →ₐ[F.K] B) :
    (F.eval x).comp (F.mapPerf f) = F.eval (x.comp f) :=
  Osc.Hom.ext (AlgHom.ext (Ban.eval_map x f))

end FieldOver

namespace Scene

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (C : Scene S F)
  (A : Type) [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

@[ext]
structure FlatArc where
  tune : C.Tune (F.perf A)
  flat : tune.Flat

variable {C A}

namespace FlatArc

variable (a : C.FlatArc A)

def evalTune (x : A →ₐ[F.K] F.K) : C.Tune F.osc :=
  a.tune.map (F.eval x)

def eval (x : A →ₐ[F.K] F.K) : C.Framed :=
  (a.evalTune x).toFramed

def strings (x : A →ₐ[F.K] F.K) : C.Strings :=
  (a.eval x).strings

variable {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

def map (f : A →ₐ[F.K] B) : C.FlatArc B :=
  ⟨_, a.flat.map (F.mapPerf f)⟩

@[simp] lemma evalTune_map (f : A →ₐ[F.K] B) (x : B →ₐ[F.K] F.K) :
    (a.map f).evalTune x = a.evalTune (x.comp f) := by
  change (a.tune.map _).map _ = _
  rw [← Tune.map_comp, F.eval_mapPerf]; rfl

@[simp] lemma eval_map (f : A →ₐ[F.K] B) (x : B →ₐ[F.K] F.K) :
    (a.map f).eval x = a.eval (x.comp f) :=
  congrArg Tune.toFramed (a.evalTune_map f x)

@[simp] lemma strings_map (f : A →ₐ[F.K] B) (x : B →ₐ[F.K] F.K) :
    (a.map f).strings x = a.strings (x.comp f) :=
  congrArg Framed.strings (a.eval_map f x)

def const (x : C.Framed) : C.FlatArc A :=
  ⟨Tune.const _ x, .const _⟩

@[simp] lemma evalTune_const (y : C.Framed) (x : A →ₐ[F.K] F.K) :
    (const y).evalTune x = Tune.ofFramed y :=
  (Tune.map_const ..).trans (Tune.const_osc _)

@[simp] lemma eval_const (y : C.Framed) (x : A →ₐ[F.K] F.K) :
    (const y).eval x = y :=
  congrArg Tune.toFramed (evalTune_const y x)

@[simp] lemma strings_const (y : C.Framed) (x : A →ₐ[F.K] F.K) :
    (const y).strings x = y.strings :=
  congrArg Framed.strings (eval_const y x)

variable {s : ℝ}

theorem lift (hs : 0 < s) {u} (h : Matrices.Near (F.perf A) (.const s) a.tune.data u) :
    ∃! b : C.FlatArc A, Tune.Near (.const s) a.tune b.tune ∧ b.tune.data = u := by
  obtain ⟨hn, hu⟩ := Tune.move_spec (.const hs) h
  refine ⟨⟨_, hn.flat hs a.flat⟩, ⟨hn, hu⟩, ?_⟩
  rintro b ⟨k, hb⟩
  exact FlatArc.ext ((k.symm.trans hn).ext (.const hs) (hb.trans hu.symm))

lemma lift_through (hs : 0 < s) {u} (h : Matrices.Near (F.perf A) (.const s) a.tune.data u)
    (x : A →ₐ[F.K] F.K) (t : C.Tune F.osc)
    (ht : Tune.Near (.const s) (a.evalTune x) t)
    (he : Matrices.map (F.eval x).w u = t.data) :
    ∃ b : C.FlatArc A, Tune.Near (.const s) a.tune b.tune ∧ b.tune.data = u ∧
      b.evalTune x = t := by
  obtain ⟨b, k, rfl⟩ := (a.lift hs h).exists
  exact ⟨b, k, rfl, (((k.map (F.eval x)).symm).trans ht).ext (.const hs) he⟩

lemma small : ∃ s : ℝ, 0 < s ∧ ∀ x y, C.Near (.const s) (a.strings x) (a.strings y) := by
  obtain ⟨s, hs, z, h⟩ := a.flat
  have k (x) : Tune.Near (.const s) (a.evalTune x) (Tune.ofFramed z) := by
    have := h.map (F.eval x)
    rwa [Tune.map_const, Tune.const_osc] at this
  exact ⟨s, hs, fun x y => ((k x).trans (k y).symm).strings (.const hs)⟩

end FlatArc

end Scene

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
