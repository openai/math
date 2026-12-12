module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TFiber
public import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# The absolute j-line

Using `ProjectiveLine` convention, a finite j is [1,j].

Also:
* The generic point: criterion for a field-valued point to be generic.
* Dimensions of finite flat covers.
* `lineBase`, base change for covers.
-/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry ProjectiveLine

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

variable {X Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

abbrev POne := ProjectiveLine (Sp ℤ)

namespace POne

instance : IsProper (toZ POne) := by
  rw [Subsingleton.elim (toZ _) (π (Sp ℤ))]
  infer_instance

instance : Smooth (toZ POne) := by
  rw [Subsingleton.elim (toZ _) (π (Sp ℤ))]
  infer_instance

instance : Subsingleton ((Sp ℤ).pt R) :=
  ⟨fun _ _ => Scheme.pt.ext (Subsingleton.elim ..)⟩

def aff : POne.Opens := chart _ 0

lemma isAffineOpen_aff : IsAffineOpen aff :=
  isAffineOpen_chart ..

/-- A potentially finite j. -/
def fin (x : R) : POne.pt R := mkPt 0 ⟨toZ _⟩ x

/-- Point of chart about infinity. -/
def inv (x : R) : POne.pt R := mkPt 1 ⟨toZ _⟩ x

@[simp] lemma fin_map (x : R) (f : R →+* S) : (fin x).map f = fin (f x) := by
  rw [fin, mkPt_map, fin]
  exact congrArg (mkPt 0 · _) (Subsingleton.elim ..)

@[simp] lemma inv_map (x : R) (f : R →+* S) : (inv x).map f = inv (f x) := by
  rw [inv, mkPt_map, inv]
  exact congrArg (mkPt 1 · _) (Subsingleton.elim ..)

@[simp] lemma fin_inj (x y : R) : fin x = fin y ↔ x = y := by simp [fin]

@[simp] lemma inv_inj (x y : R) : inv x = inv y ↔ x = y := by simp [inv]

@[simp] lemma fin_eq_inv (x y : R) : fin x = inv y ↔ x * y = 1 := by
  simp [fin, inv, mkPt_eq_iff (by decide : (0 : Fin 2) ≠ 1)]

@[simp] lemma inv_eq_fin (x y : R) : inv x = fin y ↔ x * y = 1 := by
  rw [eq_comm, fin_eq_inv, mul_comm]

@[simp] lemma fin_support [IsLocalRing R] (x : R) : (fin x).support ∈ aff :=
  support_mkPt ..

@[simp] lemma inv_support [IsLocalRing R] (x : R) :
    (inv x).support ∈ aff ↔ IsUnit x :=
  support_mkPt_iff (by decide) ..

lemma support_mem [IsLocalRing R] (x : POne.pt R) :
    x.support ∈ aff ↔ ∃ j, x = fin j := by
  rw [aff, support_mem_chart_iff, Subsingleton.elim ((π (Sp ℤ)).pt x) ⟨toZ _⟩]
  rfl

lemma cases [IsLocalRing R] (x : POne.pt R) :
    (∃ j, x = fin j) ∨ ∃ z, x = inv z := by
  obtain ⟨i,s,w,rfl⟩ := exists_mkPt x
  rw [Subsingleton.elim s ⟨toZ _⟩]
  fin_cases i
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

variable {K : Type} [Field K]

lemma support_not_mem (x : POne.pt K) : x.support ∉ aff ↔ x = inv 0 := by
  rcases cases x with ⟨z,rfl⟩|⟨z,rfl⟩
  · simp
  · simp [isUnit_iff_ne_zero]

lemma fin_pt (p : (Sp (Polynomial ℤ)).pt R) :
    fin (p.toRingHom Polynomial.X) = (ofPoly ℤ 0).pt p := by
  rw [ofPoly_pt, fin, mkPt_inj]
  exact ⟨Subsingleton.elim .., rfl⟩

lemma inv_pt (p : (Sp (Polynomial ℤ)).pt R) :
    inv (p.toRingHom Polynomial.X) = (ofPoly ℤ 1).pt p := by
  rw [ofPoly_pt, inv, mkPt_inj]
  exact ⟨Subsingleton.elim .., rfl⟩

lemma coheight_zero (x : POne) :
    Order.coheight x = 0 ↔ x = genericPoint POne := by
  rw [Order.coheight_eq_zero]
  exact ⟨fun h => (Specializes.antisymm (h (genericPoint_specializes x)) (genericPoint_specializes x)).eq, by
    rintro rfl y _
    exact genericPoint_specializes y⟩

lemma generic_mem : genericPoint POne ∈ aff :=
  (genericPoint_specializes _).mem_open aff.isOpen (fin_support (0 : ℚ))

lemma fin_generic (x : K) :
    (fin x).support = genericPoint POne ↔ Transcendental ℤ x := by
  let p := Sp.pt (Polynomial.aeval x (R := ℤ)).toRingHom
  have h : fin x = (ofPoly ℤ 0).pt p := by simpa [p] using fin_pt p
  rw [h, ← coheight_zero, Scheme.pt.support_pt, coheight_eq_of_isOpenImmersion,
    ← idealHeight_eq_coheight, Ideal.height_eq_zero_iff_eq_bot, Sp.support_asIdeal_field,
    ← RingHom.injective_iff_ker_eq_bot, transcendental_iff_injective]
  simp [p]

lemma fin_generic_rat [Algebra ℚ K] (x : K) :
    (fin x).support = genericPoint POne ↔ Transcendental ℚ x := by
  rw [fin_generic]
  exact not_congr (IsFractionRing.isAlgebraic_iff ℤ ℚ K)

lemma charZero_of_generic (x : POne.pt K) (hx : x.support = genericPoint POne) :
    CharZero K := by
  obtain ⟨j,rfl⟩ := (support_mem _).mp (hx ▸ generic_mem)
  rw [fin_generic, transcendental_iff_injective] at hx
  constructor
  intro a b h
  apply Nat.cast_injective (R := Polynomial ℤ)
  apply hx
  simpa using h

end POne

/-! ## Dimensions of finite covers -/

lemma height_map (f : X ⟶ Y) [IsFinite f] (x : X) :
    Order.height (f x) = Order.height x := by
  symm
  refine Order.height_eq_of_strictMono f f.strictMono_of_locallyQuasiFinite ?_ _
  intro a b h
  obtain ⟨a',ha,rfl⟩ := f.isClosedMap.specializingMap h.le
  exact ⟨_, lt_of_le_not_ge ha (fun h' => h.not_ge (Specializes.map h' f.continuous)), rfl⟩

lemma coheight_map (f : X ⟶ Y) [LocallyQuasiFinite f] [Flat f] (x : X) :
    Order.coheight (f x) = Order.coheight x := by
  symm
  refine Order.coheight_eq_of_strictMono f f.strictMono_of_locallyQuasiFinite ?_ _
  intro a b h
  obtain ⟨a',ha,rfl⟩ := Flat.generalizingMap f h.le
  exact ⟨_, lt_of_le_not_ge ha (fun h' => h.not_ge (Specializes.map h' f.continuous)), rfl⟩

lemma mapRes_finite (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hx : IsClosed {x}) :
    (f.mapRes x).Finite := by
  have : IsClosedImmersion (X.ptRes x).hom := isClosed_singleton_iff_isClosedImmersion.mp hx
  have e : (X.ptRes x).hom ≫ f = Sp.map (f.mapRes x) ≫ (Y.ptRes (f x)).hom :=
    congrArg Scheme.pt.hom (f.pt_ptRes _)
  have : LocallyOfFiniteType (Sp.map (f.mapRes x) ≫ (Y.ptRes (f x)).hom) := by
    rw [← e]
    infer_instance
  rw [RingHom.finite_iff_finiteType_of_isJacobsonRing]
  exact HasRingHomProperty.Spec_iff.mp
    (locallyOfFiniteType_of_comp (Sp.map (f.mapRes x)) (Y.ptRes (f x)).hom)

lemma coheight_closed (f : X ⟶ Y) [Smooth f] (x : X) (hx : IsClosed {x})
    [IsNoetherianRing (Y.Os (f x))] :
    Order.coheight x = Order.coheight (f x) + f.rdim x := by
  rw [(f.smoothAt _).relative_dimension, RingHom.trdegENat_of_finite (mapRes_finite f x hx),
    add_zero]

lemma regular_Sp [IsRegularRing R] (x : Sp R) :
    IsRegularLocalRing ((Sp R).Os x) := by
  let p : PrimeSpectrum R := x
  let : Algebra R ((structurePresheafInCommRingCat (CommRingCat.of R)).stalk p) :=
    StructureSheaf.stalkAlgebra _ p
  exact IsRegularLocalRing.of_ringEquiv (StructureSheaf.stalkIso R p).toRingEquiv

lemma regular_line [IsRegularRing R] (x : ProjectiveLine (Sp R)) :
    IsRegularLocalRing ((ProjectiveLine (Sp R)).Os x) := by
  have := regular_Sp (π _ x)
  exact ((π _).smoothAt x).regular

section
variable [IsDedekindDomain R]

lemma coheight_Sp (x : Sp R) : Order.coheight x ≤ 1 := by
  rw [← idealHeight_eq_coheight, ← WithBot.coe_le_coe]
  let : x.asIdeal.IsPrime := (show PrimeSpectrum R from x).isPrime
  refine (Ideal.height_le_ringKrullDim_of_isPrime (I := x.asIdeal)).trans ?_
  exact_mod_cast Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R)

lemma coheight_Sp_closed (h : ¬IsField R) (x : Sp R) (hx : IsClosed {x}) :
    Order.coheight x = 1 := by
  refine (coheight_Sp x).eq_or_lt.resolve_right ?_
  rw [← idealHeight_eq_coheight, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot]
  exact Ring.ne_bot_of_isMaximal_of_not_isField
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hx) h

lemma coheight_line (x : ProjectiveLine (Sp R)) : Order.coheight x ≤ 2 := by
  calc
    _ ≤ _ := (le_self_add).trans_eq ((π _).smoothAt x).relative_dimension.symm
    _ ≤ 2 := by
      rw [rdim_π, Nat.cast_one]
      exact (add_le_add (coheight_Sp _) le_rfl).trans_eq (one_add_one_eq_two)

lemma coheight_line_closed (h : ¬IsField R) (x : ProjectiveLine (Sp R)) (hx : IsClosed {x}) :
    Order.coheight x = 2 := by
  rw [coheight_closed (π _) x hx, coheight_Sp_closed h, rdim_π, Nat.cast_one, one_add_one_eq_two]
  simpa using (π _).isClosedMap _ hx

lemma coheight_finite (j : X ⟶ ProjectiveLine (Sp R)) [IsFinite j] (x : X) :
    Order.coheight x ≤ 2 :=
  (Order.coheight_le_coheight_apply_of_strictMono _ j.strictMono_of_locallyQuasiFinite x).trans
    (coheight_line _)

lemma coheight_finite_closed (j : X ⟶ ProjectiveLine (Sp R)) [IsFinite j] [Flat j]
    (h : ¬IsField R) (x : X) (hx : IsClosed {x}) :
    Order.coheight x = 2 := by
  rw [← coheight_map j]
  exact coheight_line_closed h _ (by simpa using j.isClosedMap _ hx)

end

section
variable {K : Type} [Field K] (j : X ⟶ ProjectiveLine (Sp K)) [IsFinite j]

include j

lemma dim_line_cover : topologicalKrullDim X ≤ 1 :=
  (j.dim_le_of_locallyQuasiFinite).trans_eq (by simpa using PSpace.dim K (Fin 2))

lemma dim_finite [Flat j] (x : X) : Order.height x + Order.coheight x = 1 := by
  rw [← height_map j, ← coheight_map j, ← (π _).rdim_eq, rdim_π, Nat.cast_one]

lemma rdim_line_cover [Flat j] [Smooth (j ≫ π _)] (x : X) :
    (j ≫ π _).rdim x = 1 := by
  exact_mod_cast ((j ≫ π _).rdim_eq x).trans (dim_finite j x)

end

/-! ## Base change -/

variable (R) in
/-- Base change for covers of the line. -/
def lineBase (j : X ⟶ POne) : Fiber X R ⟶ ProjectiveLine (Sp R) :=
  (isPullback_map (toZ (Sp R))).lift (Fiber.fst _ _ ≫ j) (Fiber.snd _ _) (Subsingleton.elim ..)

@[reassoc (attr := simp)] lemma lineBase_map (j : X ⟶ POne) :
    lineBase R j ≫ map (toZ (Sp R)) = Fiber.fst _ _ ≫ j :=
  (isPullback_map (toZ (Sp R))).lift_fst ..

@[reassoc (attr := simp)] lemma lineBase_π (j : X ⟶ POne) :
    lineBase R j ≫ π _ = Fiber.snd _ _ :=
  (isPullback_map (toZ (Sp R))).lift_snd ..

variable (R) in
lemma isPullback_lineBase (j : X ⟶ POne) :
    IsPullback (lineBase R j) (Fiber.fst _ _) (map (toZ (Sp R))) j := by
  refine .of_right ?_ (lineBase_map j) (isPullback_map (toZ (Sp R))).flip
  rw [lineBase_π, Subsingleton.elim (j ≫ π _) (toZ _)]
  exact (Fiber.isPullback X R).flip

instance (j : X ⟶ POne) [IsFinite j] : IsFinite (lineBase R j) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_lineBase R j).flip inferInstance

instance (j : X ⟶ POne) [Flat j] : Flat (lineBase R j) :=
  MorphismProperty.of_isPullback (P := @Flat) (isPullback_lineBase R j).flip inferInstance

@[reassoc] lemma lineBase_comp (f : X ⟶ Y) (j : Y ⟶ POne) :
    lineBase R (f ≫ j) = Fiber.xmap R f ≫ lineBase R j := by
  apply (isPullback_map (toZ (Sp R))).hom_ext <;> simp [Fiber.xmap]

@[reassoc] lemma lineBase_bmap (j : X ⟶ POne) (f : R →+* S) :
    lineBase S j ≫ map (Sp.map f) = Fiber.bmap _ f ≫ lineBase R j := by
  apply (isPullback_map (toZ (Sp R))).hom_ext <;> simp [← map_comp, Fiber.bmap]

lemma lineBase_mem (j : X ⟶ POne) (x : Fiber X R) (i : Fin 2) :
    lineBase R j x ∈ chart _ i ↔ j (Fiber.fst _ _ x) ∈ chart _ i := by
  rw [← map_preimage_chart (toZ (Sp R)), Scheme.Hom.mem_preimage,
    ← Scheme.Hom.comp_apply, lineBase_map, Scheme.Hom.comp_apply]

lemma dense_preimage_chart (j : X ⟶ ProjectiveLine (Sp R)) [Flat j] [IsDomain R]
    (i : Fin 2) : Dense (j ⁻¹' (chart (Sp R) i : Set _)) := by
  intro x
  obtain ⟨y,hy,hy'⟩ := Flat.generalizingMap j (genericPoint_specializes (j x))
  refine closure_mono (Set.singleton_subset_iff.mpr ?_) hy.mem_closure
  rw [Set.mem_preimage, hy']
  exact (genericPoint_specializes _).mem_open (chart _ i).isOpen
    ((lands_ofPoly R i).mem Classical.ofNonempty)

/-! ## Generic smoothness of normal models -/

open scoped nonZeroDivisors

instance : IsPreimmersion (toZ (Sp ℚ)) := by
  rw [Subsingleton.elim (toZ _) (Sp.map (algebraMap ℤ ℚ))]
  exact .of_isLocalization ℤ⁰

instance : Flat (toZ (Sp ℚ)) := by
  rw [Subsingleton.elim (toZ _) (Sp.map (algebraMap ℤ ℚ))]
  refine Flat.SpecMap_iff.mpr ?_
  change (algebraMap ℤ ℚ).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat ℚ ℤ⁰

instance : SurjectiveOnStalks (Fiber.fst X ℚ) :=
  MorphismProperty.of_isPullback (P := @SurjectiveOnStalks)
    (Fiber.isPullback X ℚ).flip inferInstance

instance : Flat (Fiber.fst X ℚ) :=
  MorphismProperty.of_isPullback (P := @Flat)
    (Fiber.isPullback X ℚ).flip inferInstance

lemma smooth_generic (j : X ⟶ POne) [IsFinite j]
    (hn : ∀ x, IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x)) :
    Smooth (Fiber.snd X ℚ) := by
  rw [← lineBase_π j]
  refine Scheme.Hom.smooth_of_dim_le_one _ (dim_line_cover (lineBase ℚ j)) ?_
  intro x
  let e := RingEquiv.ofBijective _ ((Fiber.fst X ℚ).bijective_mapOs_flat x)
  obtain ⟨_,_⟩ := hn (Fiber.fst X ℚ x)
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

section
variable (j : X ⟶ POne) [IsFinite j] [Flat j]

include j in
lemma rdim_generic [Algebra ℚ R] [Smooth (Fiber.snd X ℚ)] (x : Fiber X R) :
    (Fiber.snd X R).rdim x = 1 := by
  rw [Scheme.Hom.rdim_baseChange (Fiber.isPullback_bmap X (algebraMap ℚ R)),
    ← lineBase_π j]
  have : Smooth (lineBase ℚ j ≫ π _) := by rw [lineBase_π]; infer_instance
  exact rdim_line_cover _ _

omit [IsFinite j] in
lemma denseBase [IsDomain R] : Dense ((Fiber.fst X R) ⁻¹' (j ⁻¹' POne.aff)) := by
  apply Dense.mono _ (dense_preimage_chart (lineBase R j) 0)
  exact fun x => (lineBase_mem j x 0).mp

variable {K : Type} [Field K] [IsAlgClosed K]

lemma dense_gen {a : K} (ha : Transcendental ℤ a) :
    DenseRange (fun p : j.fiberPt (POne.fin a) => p.val.support) := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x,hx⟩ => ?_
  obtain ⟨y,hy,hy'⟩ := Flat.generalizingMap j (genericPoint_specializes (j x))
  let V : X.Opens := ⟨U,hU⟩
  obtain ⟨p,hp⟩ := ((V.ι ≫ j).ac_mem_range (POne.fin a)).mpr
    ⟨⟨y,hy.mem_open hU hx⟩, hy'.trans ((POne.fin_generic _).mpr ha).symm⟩
  exact ⟨_, p.support.property, ⟨V.ι.pt p, by simpa using hp⟩, rfl⟩

lemma hom_ext_gen [AlgebraicGeometry.IsReduced X] [IsSeparated (toZ Y)] {f g : X ⟶ Y}
    {a : K} (ha : Transcendental ℤ a)
    (h : ∀ x : X.pt K, j.pt x = POne.fin a → f.pt x = g.pt x) : f = g :=
  Scheme.Hom.ext_geom_dense (toZ Y) (Subsingleton.elim ..) _
    (dense_gen j ha) (fun p => h _ p.prop)

end

end OAI.NumberTheory.Transcendence.Modularity.LLC
