module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScepterWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Pre
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Over the basic locus

Along a recut through such a lens (one-slot regime of ClearSky), points
landing on the robust
basic locus of the target are also over the robust basic locus of the source.
This is on the special fiber.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Portico

variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}

private theorem common {Z : Space R.k} {C D : R.Alg} {x : Z C} {y : Z D}
    {p q} (h : point x p = point y q) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra R.k K) (_ : IsAlgClosed K)
      (_ : PerfectRing K R.p)
      (f : C ⟶ CommAlgCat.of R.k K) (g : D ⟶ CommAlgCat.of R.k K),
      primeMap f ⊥ = p ∧ primeMap g ⊥ = q ∧ Z.map f x = Z.map g y := by
  obtain ⟨L, _, _, f, g, rfl, rfl, e⟩ := (point_eq_iff_field ..).mp h
  let t := CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k L (AlgebraicClosure L))
  have eq : primeMap t ⊥ = ⊥ := Subsingleton.elim ..
  refine ⟨_, _, _, inferInstance, ?_, f ≫ t, g ≫ t,
    by rw [primeMap_comp, eq], by rw [primeMap_comp, eq],
    by rw [Space.map_comp, Space.map_comp, e]⟩
  have : CharP (AlgebraicClosure L) R.p := charP_of_injective_algebraMap
    (algebraMap R.k (AlgebraicClosure L)).injective _
  infer_instance

private lemma heath_iff [ClearSky R]
    {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (x : S.atlas ⊤ (CommAlgCat.of R.k K)) (i : R.I) :
    point x ⊥ ∈ S.heath i ↔ ¬ Mist x := by
  change point (S.fileSlot x i) ⊥ ∈ uAtlas.basic _ _ _ _ _ ↔ _
  constructor
  · rintro ⟨z, e⟩ fog
    cases z with
    | point D z q =>
      rw [ptMap_point, returnLeg.lower_refl, Category.comp_id] at e
      obtain ⟨L, _, _, _, _, f, g, _, _, eq⟩ := common e
      rw [Shape.fileSlot, ← Hom.naturality, ← Hom.naturality] at eq
      obtain ⟨_, h, _⟩ := S.exists_ticket _ _ _ eq
      have : Subsingleton L := ClearSky.fog fog g i ⟨_, h⟩
      exact not_subsingleton _ this
  · intro bright
    obtain ⟨b, rfl⟩ := not_not.mp bright
    exact S.basic_of_markable b.data i ⟨_, b.mark i⟩ _

variable {X : A.Rig} {Y : B.Rig} {V : Space R.k} {v : V ⟶ X.M.space}
  {Q : Portico X.M Y.M v}
  {c : Current S S'} {dot : Bows S S'}

public theorem Runs.heath [ClearSky R] (r : Runs c Q) (w : Paired c dot) (i : R.I) :
    ptMap Q.sp ⁻¹' Y.heath i ⊆ ptMap (X.M.gate v) ⁻¹' X.heath i := by
  intro u hy x e
  cases x with | point C x p =>
  cases u with | point D u q =>
  change point ((S.forget le_top).app x) p =
      point (X.M.special.base.app ((X.M.gate v).app u)) q at e
  obtain ⟨K, _, _, _, _, f, g, rfl, rfl, eq⟩ := common e
  rw [← Hom.naturality, ← Hom.naturality, ← Hom.naturality] at eq
  obtain ⟨a, ha⟩ := visible ((S.atlas ⊤).map f x)
  rw [← ha] at eq
  rw [← point_map] at hy
  rw [← point_map, ← ha, heath_iff]
  obtain ⟨b, s, k⟩ := r.special _ _ eq.symm
  have hb : ¬ Dark b := (heath_iff b.x i).mp (hy _ (congrArg (fun z => point z ⊥) k.symm))
  obtain ⟨d, _, _, rfl, _⟩ := (w s).resolve_right (fun h => hb h.2)
  exact fun h => h ⟨d, rfl⟩

variable {O : Layer S} {M : Model O A.T}
    {U : Space R.k} {src : U ⟶ M.space} {s : Shift X.M v M src}
    {n : ℕ} {P : Arch M (.plain S' n) B.T src} {deep : Y.O.level ≤ n}

public theorem transfer_heath [ClearSky R] (r : Runs c P) (w : Paired c dot)
    (e : Q.Reflects (ebb _ P deep) s) (i : R.I) :
    ptMap Q.sp ⁻¹' Y.heath i ⊆ ptMap (X.M.gate v) ⁻¹' X.heath i := by
  refine Runs.heath ((r.pre s).also ?_) w i
  intro D u y hy
  rw [projects_plain, ← comp_app Y.M.map, ← comp_app, e.tgt]
  exact hy.map (lowerMap _ P.recipient deep)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
