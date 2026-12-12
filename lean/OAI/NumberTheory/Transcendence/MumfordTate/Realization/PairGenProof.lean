module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PairGen
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Geometric
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Generation by pair cohomology
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Natural

open Groups Cell

variable {K : IntermediateField ℚ ℂ} {I : Type} {R : FrameRule K I}
variable [Frames.Existence] (hR : R.Natural)
variable {n : Type} [DecidableEq n] [Fintype n]

omit [Frames.Existence] in
private lemma empty {X : SchFT K} [h : IsEmpty X.X] (i : ℤ) :
    Subsingleton ((single X).HB (Sp.pt (algebraMap K ℂ)) ℚ i) := by
  have : IsEmpty (X.pt (Sp.pt (algebraMap K ℂ))) :=
    ⟨fun x => h.false (x.val.hom default)⟩
  exact (singleB _ ℚ i X).injective.subsingleton

include hR

lemma pairGen_generate_single {X : SchFT K} {i : ℤ}
    (r : (single X).Frames (algebraMap K ℂ) i n) :
    R.PairGen.Generate (R.obj r) := by
  let Y : SchFT K := ⟨_, Limits.initial.to (Sp _)⟩
  let f : Y ⟶ X := ⟨Limits.initial.to X.X, Limits.initial.hom_ext _ _⟩
  have : IsEmpty Y.X := by dsimp [Y]; infer_instance
  obtain ⟨m,⟨s⟩⟩ := (pair f).exists_frames (algebraMap K ℂ) i
  have g : R.PairGen (R.obj s) := ⟨X,Y,f,i,s,inferInstance,rfl⟩
  refine .subquotient (.of g) (.of_epi (hR.pull .val (inCone _) s r) ?_)
  refine (LinearMap.surjective_toMatrixOver_mulVec ..).mpr (fun x => ?_)
  exact (exact_pullS_pullS _ ℚ (singleMap f) i x).mp ((empty (X := Y) i).elim _ _)

lemma pairGen_generate_rat {X : SchFT ℚ} {i : ℤ}
    (r : (single X).Frames (algebraMap ℚ ℂ) i n) :
    R.PairGen.Generate (R.obj r) := by
  let c := X.cart (Sp.map (algebraMap ℚ K))
  have h := Along.isCart_singleCart c
  obtain ⟨m,⟨s⟩⟩ := (single (X.baseChange (Sp.map (algebraMap ℚ K)))).exists_frames
    (algebraMap K ℂ) i
  refine .subquotient (hR.pairGen_generate_single s)
    (.of_mono (hR.along .val (Along.singleCart c) (Subsingleton.elim ..) r s) ?_)
  exact (LinearMap.injective_toMatrixOver_mulVec ..).mpr (h.bijective_pullB ..).1

theorem pairGen_generate [ForgetToQ] [Reduction] (hK : K ≤ qbar) :
    R.PairGen.Generate = R.Geometric := by
  apply le_antisymm
  · refine RSys.Pred.generate_le ?_ R.closed
    rintro _ _ _ _ ⟨X,Y,f,i,r,_,rfl⟩
    exact hR.geometric hK .val _
  · let r := Frames.ofB (Gm.hbBasis (Sp.pt (algebraMap ℚ ℂ)) ℚ)
    have ht : R.ReadsTate (R.obj r).dual (algebraMap ℚ ℂ) := (hR.reads .rat r).dual
    rintro _ _ _ _ hx
    obtain ⟨A,i,a,-,-,m,s,h⟩ := (Reduction.sources hR ht).affine hx
    exact .subquotient (R.PairGen.tensorClosed_generate.tateTwist
      (hR.pairGen_generate_rat s) (.dual (hR.pairGen_generate_rat r)) a) h

end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Natural
