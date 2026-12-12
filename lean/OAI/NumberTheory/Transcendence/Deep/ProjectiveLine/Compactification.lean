module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Cart
import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Compactifications of `A1` and `Gm`

The two marked points zero and infinity form a relative strict normal
crossings divisor on the projective line over any base. We exhibit the
ordinary and Laurent polynomial presentations of its one- and two-puncture
opens and obtain explicit `SnPair`s exported as `A1.snPair` and `Gm.snPair`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence (SnPair)

namespace AlgebraicGeometry

namespace ProjectiveLine

variable {S T : Scheme.{0}}

/-- Ideal cutting out the center of a chart. -/
def centerIdeal (S : Scheme.{0}) (i : Fin 2) : (ProjectiveLine S).IdealSheafData :=
  (center S i).ker

private lemma comap_ker_aux {X Y A B : Scheme.{0}} {i : A ⟶ X} {j : B ⟶ Y}
    {f : A ⟶ B} {g : X ⟶ Y} (sq : IsPullback i f g j) [IsClosedImmersion j] :
    j.ker.comap g = i.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom, sq.isoPullback_hom_fst]

lemma comap_map_centerIdeal (f : S ⟶ T) (i : Fin 2) :
    (centerIdeal T i).comap (map f) = centerIdeal S i :=
  comap_ker_aux (isPullback_center_map i f)

lemma support_centerIdeal (S : Scheme.{0}) (i : Fin 2) :
    ((centerIdeal S i).support : Set (ProjectiveLine S)) = Set.range (center S i) := by
  rw [centerIdeal, Scheme.Hom.support_ker,
    (center S i).isClosedEmbedding.isClosed_range.closure_eq]

lemma notMem_centerIdeal_iff (x : ProjectiveLine S) {i j : Fin 2} (hij : i ≠ j) :
    x ∉ (centerIdeal S i).support ↔ x ∈ chart S j := by
  change x ∉ ((centerIdeal S i).support : Set (ProjectiveLine S)) ↔ _
  rw [support_centerIdeal, range_center S hij, Set.notMem_compl_iff]
  rfl

lemma comap_ofAffine_centerIdeal (S : Scheme.{0}) (i : Fin 2) :
    (centerIdeal S i).comap (ofAffine S i) =
    (AffineSpace.homOfVector (𝟙 S) (fun _ : Unit => 0)).ker := by
  refine comap_ker_aux (f := 𝟙 S) (j := center S i) ?_
  have h : AffineSpace.homOfVector (𝟙 S) (fun _ : Unit => 0) ≫ ofAffine S i =
      center S i := rfl
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  rw [Category.id_comp, h]

lemma comap_ofAffine_centerIdeal_of_ne (S : Scheme.{0}) {i j : Fin 2} (hij : i ≠ j) :
    (centerIdeal S i).comap (ofAffine S j) = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
  refine le_bot_iff.mp fun x hx => ?_
  exact ((notMem_centerIdeal_iff _ hij).mpr ((lands_ofAffine S j).mem x) hx).elim

private lemma comap_ofAffine_eq_coordIdeal (S : Scheme.{0}) (i : Fin 2) :
    (centerIdeal S i).comap (ofAffine S i) = AffineSpace.coordIdeal S () := by
  rw [comap_ofAffine_centerIdeal, AffineSpace.ker_origin _
    (AffineSpace.homOfVector_over ..), AffineSpace.originIdeal_eq]
  · simp
  · intro k
    funext x
    rw [AffineSpace.rawMap_apply, AffineSpace.homOfVector_appTop_coord, map_zero]
    rfl

lemma exists_ofAffine (x : ProjectiveLine S) :
    ∃ i y, ofAffine S i y = x := by
  obtain ⟨i, hi⟩ := exists_mem_chart x
  refine ⟨i, ?_⟩
  change x ∈ Set.range (ofAffine S i)
  rw [range_ofAffine]
  exact hi

lemma snc_centerIdeal (S : Scheme.{0}) : (π S).SNC (centerIdeal S) := by
  refine Scheme.Hom.snc_iff.mpr fun x => ?_
  obtain ⟨j, y, rfl⟩ := exists_ofAffine x
  apply Scheme.Hom.SNCAt.of_open
  rw [ofAffine_π]
  let D (i : Fin 2) := (centerIdeal S i).comap (ofAffine S j)
  have eq (i : Scheme.Hom.active y D) : i.val = j := by
    by_contra h
    have := i.property
    dsimp only [D] at this
    rw [comap_ofAffine_centerIdeal_of_ne S h] at this
    exact this
  have he (i : Scheme.Hom.active y D) : D i = AffineSpace.coordIdeal S () := by
    rw [eq]
    exact comap_ofAffine_eq_coordIdeal ..
  change Scheme.Hom.SNCAt _ y D
  refine .of_coord ?_ (AffineSpace.chart y).coord (e := fun _ => ()) ?_ ?_
  · intro i
    rw [he]
    exact (AffineSpace.fg_coordIdeal S ()).fgAt y
  · exact fun i k _ => Subtype.ext ((eq i).trans (eq k).symm)
  · intro i
    rw [he]
    exact AffineSpace.stalk_coordIdeal ..

lemma snc_centerIdeal_singleton (S : Scheme.{0}) (i : Fin 2) :
    (π S).SNC (fun _ : Fin 1 => centerIdeal S i) :=
  (snc_centerIdeal S).restrict (e := fun _ => i)
    (fun _ _ _ => Subsingleton.elim _ _)

end ProjectiveLine

open ProjectiveLine

variable (R : Type) [CommRing R]

namespace A1

/-- Inclusion of `A1` at chart zero. -/
def j : (A1 R).X ⟶ ProjectiveLine (Sp R) :=
  ofPoly R 0

instance : IsOpenImmersion (j R) :=
  inferInstanceAs (IsOpenImmersion (ofPoly R 0))

@[simp] lemma opensRange_j : (j R).opensRange = chart (Sp R) 0 :=
  opensRange_ofPoly ..

@[simp] lemma range_j : Set.range (j R) = chart (Sp R) 0 :=
  range_ofPoly ..

lemma lands_j : Lands (j R) 0 :=
  lands_ofPoly ..

@[reassoc (attr := simp)] lemma j_π :
    j R ≫ π (Sp R) = (A1 R).π :=
  ofPoly_π ..

lemma coord_j : (lands_j R).coord = coord R :=
  coord_ofPoly ..

lemma j_eq_mk : j R = mk 0 (A1 R).π (coord R) :=
  ofPoly_eq_mk ..

lemma preimage_j :
    j R ⁻¹ᵁ chart (Sp R) 1 = (A1 R).X.basicOpen (coord R) :=
  preimage_ofPoly R zero_ne_one

variable {R}

lemma rdim_π (x : (A1 R).X) : (A1 R).π.rdim x = 1 := by
  rw [← j_π, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale,
    zero_add, ProjectiveLine.rdim_π]

@[reassoc]
lemma lift_j {X : Scheme.{0}} (f : X ⟶ Sp R) (x : Γ(X, ⊤)) :
    lift f x ≫ j R = mk 0 f x := by
  rw [j_eq_mk, comp_mk, lift_π, lift_coord]

variable {A : Type} [CommRing A]

@[reassoc]
lemma j_map (f : Sp R ⟶ Sp A) :
    j R ≫ ProjectiveLine.map f = (cart f).hom ≫ j A := by
  rw [j_eq_mk, j_eq_mk, mk_map, comp_mk, (cart f).pb.w, cart_coord]

/-- Compactification of `A1`. -/
@[implicit_reducible] def snPair (R : Type) [CommRing R] : SnPair (Sp R) where
  bar := PSpace.rel (Fin 2) (Sp R)
  Label := Fin 1
  D _ := centerIdeal (Sp R) 1
  snc := snc_centerIdeal_singleton ..
  U := A1 R
  j := ⟨j R, j_π R⟩
  openImm := inferInstanceAs (IsOpenImmersion (j R))
  range := by
    change ∀ x : ProjectiveLine (Sp R),
      x ∈ Set.range (j R) ↔ ∀ _ : Fin 1, x ∉ (centerIdeal (Sp R) 1).support
    intro x
    rw [range_j, forall_const, notMem_centerIdeal_iff x one_ne_zero]
    rfl

@[implicit_reducible] def snCart (f : Sp R ⟶ Sp A) :
    SnPair.Cart f (snPair R) (snPair A) where
  bar := PSpace.relCart (Fin 2) f
  U := cart f
  comm := j_map f

end A1

namespace Gm

/-- Inclusion of `Gm` in the projective line. -/
def j : (Gm R).X ⟶ ProjectiveLine (Sp R) :=
  (toA1 R).hom ≫ A1.j R

instance : IsOpenImmersion (j R) := by unfold j; infer_instance

@[simp] lemma opensRange_j :
    (j R).opensRange = chart (Sp R) 0 ⊓ chart (Sp R) 1 := by
  unfold j
  rw [Scheme.Hom.opensRange_comp, opensRange_toA1, ← A1.preimage_j,
    Scheme.Hom.image_preimage_eq_opensRange_inf, A1.opensRange_j]

@[simp] lemma range_j :
    Set.range (j R) =
    (chart (Sp R) 0 : Set (ProjectiveLine (Sp R))) ∩ chart (Sp R) 1 :=
  congrArg (fun U : (ProjectiveLine (Sp R)).Opens =>
    (U : Set (ProjectiveLine (Sp R)))) (opensRange_j R)

@[reassoc (attr := simp)] lemma j_π :
    j R ≫ π (Sp R) = (Gm R).π := by
  rw [j, Category.assoc, A1.j_π, (toA1 R).over]

lemma j_eq_mk : j R = mk 0 (Gm R).π (coord R) := by
  rw [j, A1.j_eq_mk, comp_mk, toA1_coord, (toA1 R).over]

lemma j_eq_mk_one : j R = mk 1 (Gm R).π ↑((coord R)⁻¹) := by
  rw [j_eq_mk, mk_eq_iff zero_ne_one]
  exact ⟨rfl, Units.mul_inv ..⟩

lemma lands_j (i : Fin 2) : Lands (j R) i := by
  fin_cases i
  · rw [j_eq_mk]; exact lands_mk ..
  · rw [j_eq_mk_one]; exact lands_mk ..

lemma coord_j : (lands_j R 0).coord = coord R := by
  rw [coord_congr (j_eq_mk R) _ (lands_mk ..), coord_mk]

lemma coord_j_one : (lands_j R 1).coord = ↑((coord R)⁻¹) := by
  rw [coord_congr (j_eq_mk_one R) _ (lands_mk ..), coord_mk]

variable {R}

lemma rdim_π (x : (Gm R).X) : (Gm R).π.rdim x = 1 := by
  rw [← j_π, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale,
    zero_add, ProjectiveLine.rdim_π]

@[reassoc]
lemma lift_j {X : Scheme.{0}} (f : X ⟶ Sp R) (x : Γ(X, ⊤)ˣ) :
    lift f x ≫ j R = mk 0 f x := by
  rw [j_eq_mk, comp_mk, lift_π, lift_coord_val]

variable {A : Type} [CommRing A]

@[reassoc]
lemma j_map (f : Sp R ⟶ Sp A) :
    j R ≫ ProjectiveLine.map f = (cart f).hom ≫ j A := by
  rw [j_eq_mk, j_eq_mk, mk_map, comp_mk, (cart f).pb.w, cart_coord_val]

/-- Compactification of `Gm`. -/
@[implicit_reducible] def snPair (R : Type) [CommRing R] : SnPair (Sp R) where
  bar := PSpace.rel (Fin 2) (Sp R)
  Label := Fin 2
  D := centerIdeal (Sp R)
  snc := snc_centerIdeal (Sp R)
  U := Gm R
  j := ⟨j R, j_π R⟩
  openImm := inferInstanceAs (IsOpenImmersion (j R))
  range := by
    change ∀ x : ProjectiveLine (Sp R),
      x ∈ Set.range (j R) ↔ ∀ i, x ∉ (centerIdeal (Sp R) i).support
    intro x
    rw [range_j, Fin.forall_fin_two,
      notMem_centerIdeal_iff x zero_ne_one, notMem_centerIdeal_iff x one_ne_zero]
    exact and_comm

@[implicit_reducible] def snCart (f : Sp R ⟶ Sp A) :
    SnPair.Cart f (snPair R) (snPair A) where
  bar := PSpace.relCart (Fin 2) f
  U := cart f
  comm := j_map f

end Gm

end AlgebraicGeometry
