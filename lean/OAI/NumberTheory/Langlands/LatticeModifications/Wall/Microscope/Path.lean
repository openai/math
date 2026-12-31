module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Transfer

/-! Local film of a harbor Path gives actual integral frames -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open AlgebraicGeometry.Langlands

open Exchange
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {X Y : Slip F.K}

variable {u : C.MerTune (Q X)} {f : X →ₐ[F.K] Y} {v : C.Tune (Q Y)} {B : Osc F}

theorem Film.pull (h : Film u f v) (g : Osc.Hom (Q Y) B) (i) :
    ((v.map g).mer i).string = (u.map (g.comp (res f)) i).string := by
  rw [Scene.Tune.mer_map,Scene.MerTune.map_comp]
  change ((v.mer i).map (C.merTagsHom g i)).string =
    ((u.map (res f) i).map (C.merTagsHom g i)).string
  rw [Tags.Framed.map_string,Tags.Framed.map_string,h i]

theorem Film.overlap (h : Film u f v) {Y' : Slip F.K}
    {f' : X →ₐ[F.K] Y'} {v'} (h' : Film u f' v')
    (g : Osc.Hom (Q Y) B) (g' : Osc.Hom (Q Y') B)
    (e : g.comp (res f) = g'.comp (res f')) :
    ∃! a, Shape.Transfer (v.map g) (v'.map g') a := by
  have eq (i) := h.pull g i
  simp only [e,← h'.pull,Scene.Tune.mer,Tags.Framed.map_string] at eq
  obtain ⟨a,ha⟩ := Shape.Transfer.of_string Witt.Frame.algebraMap_injective
    (x := v.map g) (y := v'.map g')
    (fun i => Tags.String.map_toMer_injective _ _ (eq i))
  exact ⟨a,ha,fun _ hb => Shape.Transfer.unique Witt.Frame.algebraMap_injective hb ha⟩

theorem Film.point {x : C.Path X} (h : Film x.tune f v) (y : Y.pt) :
    (v.map (F.eval y)).toFramed.strings = x.strings (y.comp f) := by
  funext i
  have e := h.pull (F.eval y) i
  rw [res,F.eval_mapPerf,← x.match_strings,Scene.Tune.mer,Tags.Framed.map_string] at e
  exact Tags.String.map_toMer_injective _ _ e

abbrev slip {G : Ground} (F : FieldOver G) (A : Type)
    [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] : Slip F.K :=
  ⟨AffinoidAlg.of _ A⟩

/-- A harbored path is integrally locally framed (on a finite affinoid-domain cover).
`Film.point` identifies actual classical-point strings and `Film.overlap` gives frame
changes (at arbitrary refinement, unique). -/
theorem harbor_frame {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] {x : C.Path A} {b : ℝ} {n : ℕ}
    (h : x.Harbor b n) :
    (slip F A).Locally fun _ f => ∃ v, Film (X := slip F A) (C := C) x.tune f v :=
  local_film fun i => (h.dock i).imp fun _ => And.left
