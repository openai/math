module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Points of projective space and homogeneous coordinates

For every ring:

* `InChart x i`, with the vector of affine coordinates `normVec i x`
  (totalized zero outside), and `ofChart` to go back
* `Rep x v` (vector represents point), `Unimod v` (unimodular), `ofVec`

Vectors represent points modulo units. Of course this only reaches points
with trivial `O(1)`, but that includes all points over local rings
(`exists_rep`). We allow infinitely many coordinates.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace AlgebraicGeometry

universe u
variable {R : Type u} [CommRing R]


lemma Scheme.pt.rawMap_rawOf_appLE {X : Scheme.{u}} (x : X.pt R)
    (U : X.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    x.hom.rawMap (X.rawOf U s) = Sp.raw (Sp.global.symm (x.hom.appLE U ⊤ h s)) := by
  funext i
  have hi : x.hom i ∈ U := h trivial
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply s hi, Scheme.Hom.mapOs_germOs,
    Sp.raw_eq_germ, RingEquiv.apply_symm_apply]
  exact ((Sp R).germOs_res (homOfLE h) i trivial _).symm

lemma Scheme.pt.eval_rawOf_appLE [IsLocalRing R] {X : Scheme.{u}} (x : X.pt R)
    (U : X.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    x.eval (X.rawOf U s) = Sp.global.symm (x.hom.appLE U ⊤ h s) := by
  conv_lhs => rw [← x.pt_hom_id, Scheme.pt.eval_pt]
  rw [x.rawMap_rawOf_appLE U h, Sp.eval_raw, Sp.toRingHom_pt, RingHom.id_apply]

end AlgebraicGeometry

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]

/-- The point factors through chart i. -/
def InChart (x : (PSpace ι).pt R) (i : ι) : Prop := ⊤ ≤ x.hom ⁻¹ᵁ chart i

open Classical in
/-- Homogeneous coordinates of x, normalized to have 1 at i. -/
def normVec (i : ι) (x : (PSpace ι).pt R) (j : ι) : R :=
  if h : InChart x i then Sp.global.symm (x.hom.appLE _ _ h (ratio i j)) else 0


variable {x y : (PSpace ι).pt R} {i j : ι}

lemma inChart_iff [IsLocalRing R] : InChart x i ↔ x.support ∈ chart i :=
  ⟨fun h => h trivial, fun h k _ => (x.specializes_support k).mem_open (chart i).isOpen h⟩

lemma exists_inChart [IsLocalRing R] (x : (PSpace ι).pt R) : ∃ i, InChart x i := by
  simp only [inChart_iff]
  exact exists_mem_chart x.support

namespace InChart

lemma map (h : InChart x i) (f : R →+* S) : InChart (x.map f) i :=
  fun k _ => @h (Sp.map f k) trivial

lemma normVec_def (h : InChart x i) (j : ι) :
    normVec i x j = Sp.global.symm (x.hom.appLE _ _ h (ratio i j)) :=
  dite_eq_left h

lemma normVec_self (h : InChart x i) : normVec i x i = 1 := by
  rw [h.normVec_def, ratio_self, map_one, map_one]

lemma normVec_eq_eval [IsLocalRing R] (h : InChart x i) (j : ι) :
    normVec i x j = x.eval ((PSpace ι).rawOf _ (ratio i j)) := by
  rw [x.eval_rawOf_appLE _ h, h.normVec_def]

lemma normVec_map (h : InChart x i) (f : R →+* S) (j : ι) :
    normVec i (x.map f) j = f (normVec i x j) := by
  rw [(h.map f).normVec_def, h.normVec_def]
  unfold Scheme.pt.map
  dsimp only
  rw [← (Sp.map f).appLE_appTop_apply _ _ h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) _


lemma ext (h : InChart x i) (h' : InChart y i)
    (e : ∀ j, normVec i x j = normVec i y j) : x = y := by
  apply Scheme.pt.ext
  refine hom_ext_chart i h h' (fun j _ => Sp.global.symm.injective ?_)
  rw [← h.normVec_def, ← h'.normVec_def, e]

end InChart

lemma exists_normVec (i : ι) (w : {j // j ≠ i} → R) :
    ∃ x : (PSpace ι).pt R, InChart x i ∧ ∀ j : {j // j ≠ i}, normVec i x j = w j := by
  obtain ⟨f, hf, hw⟩ := exists_hom_chart (T := Sp R) i (fun j => Sp.global (w j))
  let x : (PSpace ι).pt R := ⟨f⟩
  have h : InChart x i := hf
  refine ⟨x, h, fun j => ?_⟩
  rw [h.normVec_def]
  exact (congrArg _ (hw j)).trans (Sp.global.symm_apply_apply _)

/-- The point in chart i with specified coordinates other than i. -/
def ofChart (i : ι) (w : {j // j ≠ i} → R) : (PSpace ι).pt R :=
  (exists_normVec i w).choose

@[simp] lemma inChart_ofChart (i : ι) (w : {j // j ≠ i} → R) :
    InChart (ofChart i w) i :=
  (exists_normVec i w).choose_spec.1

lemma normVec_ofChart (w : {j // j ≠ i} → R) (h : j ≠ i) :
    normVec i (ofChart i w) j = w ⟨j, h⟩ :=
  (exists_normVec i w).choose_spec.2 ⟨j, h⟩


@[simp] lemma normVec_ofChart_coe (w : {j // j ≠ i} → R) (k : {j // j ≠ i}) :
    normVec i (ofChart i w) k = w k :=
  normVec_ofChart _ k.property

@[simp] lemma normVec_ofChart_self (w : {j // j ≠ i} → R) :
    normVec i (ofChart i w) i = 1 :=
  (inChart_ofChart _ _).normVec_self

lemma InChart.ofChart_normVec (h : InChart x i) :
    ofChart i (fun j => normVec i x j) = x := by
  refine (inChart_ofChart _ _).ext h fun j => ?_
  by_cases hj : j = i
  · subst j; rw [normVec_ofChart_self, h.normVec_self]
  · rw [normVec_ofChart _ hj]

@[simp] lemma map_ofChart (w : {j // j ≠ i} → R) (f : R →+* S) :
    (ofChart i w).map f = ofChart i (fun j => f (w j)) := by
  apply ((inChart_ofChart _ _).map f).ext (inChart_ofChart _ _)
  intro j
  rw [(inChart_ofChart _ _).normVec_map]
  by_cases hj : j = i
  · subst j; rw [normVec_ofChart_self, map_one, normVec_ofChart_self]
  · rw [normVec_ofChart _ hj, normVec_ofChart _ hj]

/-! ## Local tests and transitions -/

private lemma local_eq {a b : R}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T), f a = f b) :
    a = b :=
  Sp.raw_injective (funext fun _ => h _)

private lemma local_chart
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T), InChart (x.map f) i) :
    InChart x i := by

  intro k _
  have hh := inChart_iff.mp (h ((Sp R).ptOs k).toRingHom)
  rw [← x.pt_hom, Sp.pt_toRingHom, Scheme.pt.support_pt, Scheme.pt.support_ptOs] at hh
  exact hh

namespace InChart

private lemma evalOs_formula [IsLocalRing R] (h : InChart x i) (j : ι) :
    normVec i x j =
      x.evalOs ((PSpace ι).germOs _ _ (inChart_iff.mp h) (ratio i j)) := by
  rw [h.normVec_eq_eval, x.eval_def, (PSpace ι).rawOf_apply _ (inChart_iff.mp h)]

private lemma unit_local [IsLocalRing R] (h : InChart x i) (j : ι) :
    IsUnit (normVec i x j) ↔ InChart x j := by
  rw [h.evalOs_formula, isUnit_map_iff, inChart_iff (i := j)]
  exact isUnit_germ_ratio ..

private lemma mul_local [IsLocalRing R] (h : InChart x i) (h' : InChart x j) (k : ι) :
    normVec i x j * normVec j x k = normVec i x k := by
  rw [h.evalOs_formula, h'.evalOs_formula, h.evalOs_formula, ← map_mul]
  exact congrArg x.evalOs (germ_ratio_mul ..)

lemma normVec_mul (h : InChart x i) (h' : InChart x j) (k : ι) :
    normVec i x j * normVec j x k = normVec i x k := by
  apply local_eq
  intro T _ _ f
  rw [map_mul, ← h.normVec_map, ← h'.normVec_map, ← h.normVec_map]
  exact (h.map f).mul_local (h'.map f) _


lemma isUnit_normVec_iff (h : InChart x i) (j : ι) :
    IsUnit (normVec i x j) ↔ InChart x j := by
  constructor
  · intro hu
    apply local_chart
    intro T _ _ f
    rw [← (h.map f).unit_local, h.normVec_map]
    exact hu.map _
  · intro hj
    exact isUnit_iff_exists_inv.mpr ⟨_, (h.normVec_mul hj _).trans h.normVec_self⟩

end InChart

/-! ## Unimodular vectors and representation -/

def Unimod (v : ι → R) : Prop := Ideal.span (Set.range v) = ⊤

variable {v w : ι → R}

lemma unimod_of_isUnit (h : IsUnit (v i)) : Unimod v :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) h

lemma Unimod.exists_isUnit [IsLocalRing R] (h : Unimod v) : ∃ i, IsUnit (v i) := by
  by_contra! hh
  have e : Ideal.span (Set.range v) ≤ IsLocalRing.maximalIdeal R :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hh i)
  rw [h] at e
  exact Ideal.IsPrime.ne_top inferInstance (top_unique e)

lemma unimod_iff [IsLocalRing R] : Unimod v ↔ ∃ i, IsUnit (v i) :=
  ⟨Unimod.exists_isUnit, fun ⟨_, h⟩ => unimod_of_isUnit h⟩

lemma Unimod.map (h : Unimod v) (f : R →+* S) : Unimod (f ∘ v) := by
  rw [Unimod, Set.range_comp, ← Ideal.map_span, h, Ideal.map_top]


lemma Unimod.unit_smul (h : Unimod v) (u : Rˣ) : Unimod (u • v) := by
  apply top_unique
  rw [← h]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have e : (u • v) i ∈ Ideal.span (Set.range (u • v)) :=
    Ideal.subset_span (Set.mem_range_self i)
  have := Ideal.mul_mem_left _ (↑(u⁻¹) : R) e
  change ↑(u⁻¹) * (u * v i) ∈ _ at this
  rwa [← mul_assoc, Units.inv_mul, one_mul] at this

lemma Unimod.exists_coeff (h : Unimod v) :
    ∃ (s : Finset ι) (c : ι → R), ∑ i ∈ s, c i * v i = 1 := by
  have h1 : 1 ∈ Ideal.span (Set.range v) := h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := R)).mp h1
  exact ⟨c.support, c, hc⟩

lemma Unimod.isUnit_factor (h : Unimod v) (a : R) (h' : ∀ i, v i = a * w i) :
    IsUnit a := by
  obtain ⟨s, c, hc⟩ := h.exists_coeff
  apply isUnit_iff_exists_inv.mpr
  refine ⟨∑ i ∈ s, c i * w i, ?_⟩
  rw [Finset.mul_sum, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [h', mul_left_comm]


lemma Unimod.exists_unit_smul (hv : Unimod v) (hw : Unimod w)
    (h : ∀ i j, v i * w j = v j * w i) : ∃ u : Rˣ, u • v = w := by
  obtain ⟨s, c, hc⟩ := hv.exists_coeff
  let a := ∑ i ∈ s, c i * w i
  have e (j) : w j = a * v j := calc
    _ = (∑ i ∈ s, c i * v i) * w j := by rw [hc, one_mul]
    _ = _ := by
      dsimp only [a]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc, h, mul_comm (v j), mul_assoc]
  exact ⟨(hw.isUnit_factor a e).unit, funext fun j => (e j).symm⟩

/-- A vector of homogeneous coordinates on a point. Defined by agreement on
charts after testing over local rings. -/
structure Rep (x : (PSpace ι).pt R) (v : ι → R) : Prop where
  unimod : Unimod v
  on_chart : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T) (i : ι),
    InChart (x.map f) i → ∀ j, f (v i) * normVec i (x.map f) j = f (v j)

namespace Rep

lemma map (h : Rep x v) (f : R →+* S) : Rep (x.map f) (f ∘ v) := by
  refine ⟨h.unimod.map _, ?_⟩
  intro T _ _ g i
  rw [Scheme.pt.map_map]
  exact h.on_chart (g.comp f) i


lemma mul_normVec (h : Rep x v) (hi : InChart x i) (j : ι) :
    v i * normVec i x j = v j := by
  apply local_eq
  intro T _ _ f
  rw [map_mul, ← hi.normVec_map]
  exact h.on_chart f i (hi.map f) j

lemma inChart_iff (h : Rep x v) : InChart x i ↔ IsUnit (v i) := by
  constructor
  · exact fun hi => h.unimod.isUnit_factor _ (fun _ => (h.mul_normVec hi _).symm)
  · intro hi
    apply local_chart
    intro T _ _ f
    obtain ⟨j, hj⟩ := exists_inChart (x.map f)
    rw [← hj.isUnit_normVec_iff]
    have hu := hi.map f
    rw [← h.on_chart f j hj i] at hu
    exact isUnit_of_mul_isUnit_right hu

lemma smul_normVec (h : Rep x v) (hi : InChart x i) : v i • normVec i x = v :=
  funext (h.mul_normVec hi)

lemma unit_smul (h : Rep x v) (u : Rˣ) : Rep x (u • v) := by
  refine ⟨h.unimod.unit_smul _, ?_⟩
  intro T _ _ f i hi j
  change f (u * v i) * _ = f (u * v j)
  rw [map_mul, mul_assoc, h.on_chart f i hi, map_mul]

lemma cross (h : Rep x v) (k : Rep x w) (i j : ι) : v i * w j = v j * w i := by
  apply local_eq
  intro T _ _ f
  obtain ⟨a, ha⟩ := exists_inChart (x.map f)
  rw [map_mul, map_mul, ← h.on_chart f a ha i, ← h.on_chart f a ha j,
    ← k.on_chart f a ha i, ← k.on_chart f a ha j]
  ac_rfl


lemma exists_unit_smul (h : Rep x v) (k : Rep x w) : ∃ u : Rˣ, u • v = w :=
  h.unimod.exists_unit_smul k.unimod (h.cross k)

lemma unique (h : Rep x v) (k : Rep y v) : x = y := by
  apply Scheme.pt.ext_local
  intro T _ _ f
  obtain ⟨a, ha⟩ := exists_inChart (x.map f)
  have hu : IsUnit (f (v a)) := (h.map f).inChart_iff.mp ha
  have hy := (k.map f).inChart_iff.mpr hu
  exact ha.ext hy (fun i => hu.mul_right_inj.mp
    ((h.on_chart f a ha i).trans (k.on_chart f a hy i).symm))

lemma eq_iff (h : Rep x v) (k : Rep y w) :
    x = y ↔ ∃ u : Rˣ, u • v = w := by
  constructor
  · rintro rfl
    exact h.exists_unit_smul k
  · rintro ⟨u, rfl⟩
    exact (h.unit_smul u).unique k

lemma eq_iff_cross (h : Rep x v) (k : Rep y w) :
    x = y ↔ ∀ i j, v i * w j = v j * w i := by
  constructor
  · rintro rfl; exact h.cross k
  · exact fun hh => (h.eq_iff k).mpr (h.unimod.exists_unit_smul k.unimod hh)

end Rep

lemma InChart.rep (hi : InChart x i) : Rep x (normVec i x) := by
  refine ⟨unimod_of_isUnit (i := i) (by rw [hi.normVec_self]; exact isUnit_one), ?_⟩
  intro T _ _ f j hj k
  rw [← hi.normVec_map, ← hi.normVec_map]
  exact (hi.map f).normVec_mul hj k


lemma exists_rep [IsLocalRing R] (x : (PSpace ι).pt R) : ∃ v, Rep x v := by
  obtain ⟨i, hi⟩ := exists_inChart x
  exact ⟨_, hi.rep⟩

lemma InChart.rep_iff (hi : InChart x i) :
    Rep x v ↔ IsUnit (v i) ∧ ∀ j, v i * normVec i x j = v j := by
  constructor
  · exact fun h => ⟨h.inChart_iff.mp hi, h.mul_normVec hi⟩
  · rintro ⟨hu, hv⟩
    have e : hu.unit • normVec i x = v := funext hv
    exact e ▸ hi.rep.unit_smul hu.unit

/-! ## Existence -/

private lemma exists_pt_unit (hi : IsUnit (v i)) :
    ∃ x : (PSpace ι).pt R, Rep x v := by
  let w := fun j : {j // j ≠ i} => ↑(hi.unit⁻¹) * v j
  refine ⟨ofChart i w, (inChart_ofChart i w).rep_iff.mpr ⟨hi, fun j => ?_⟩⟩
  by_cases hj : j = i
  · subst j; rw [normVec_ofChart_self, mul_one]
  · rw [normVec_ofChart _ hj]
    change hi.unit * (↑(hi.unit⁻¹) * v j) = v j
    rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma exists_pt_local [IsLocalRing R] (hv : Unimod v) :
    ∃ x : (PSpace ι).pt R, Rep x v := by
  obtain ⟨i, hi⟩ := hv.exists_isUnit
  exact exists_pt_unit hi


lemma Unimod.exists_pt (hv : Unimod v) : ∃ x : (PSpace ι).pt R, Rep x v := by
  choose F hF using (fun {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T) =>
    exists_pt_local (hv.map f))
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of R) v hv).openCover
  obtain ⟨g, hg⟩ := Scheme.exists_localPt_of_cover (fun z => F z.toRingHom) 𝒰 (by
    intro i
    let f := algebraMap R (Localization.Away (v i))
    obtain ⟨x, hx⟩ := exists_pt_unit (v := f ∘ v) (i := i)
      (IsLocalization.Away.algebraMap_isUnit _)
    refine ⟨x.hom, ?_⟩
    intro T _ _ z
    change x.hom.pt _ = F ((Sp.map f).pt z).toRingHom
    obtain ⟨a, rfl⟩ := Sp.ptEquiv.symm.surjective z
    change x.map a = F ((Sp.map f).pt (Sp.pt a)).toRingHom
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
    exact (hx.map a).unique (hF (a.comp f)))
  refine ⟨⟨g⟩, hv, ?_⟩
  intro T _ _ f i
  have hf : (⟨g⟩ : (PSpace ι).pt R).map f = F f :=
    (hg (Sp.pt f)).trans (congrArg F (Sp.toRingHom_pt f))
  rw [hf]
  exact fun h => (hF f).mul_normVec h


/-- The projective point defined by a unimodular vector. -/
def ofVec (v : ι → R) (hv : Unimod v) : (PSpace ι).pt R := hv.exists_pt.choose

lemma rep_ofVec (v : ι → R) (hv : Unimod v) : Rep (ofVec v hv) v :=
  hv.exists_pt.choose_spec

lemma Rep.ofVec_eq (h : Rep x v) : ofVec v h.unimod = x :=
  (rep_ofVec _ _).unique h

@[simp] lemma inChart_ofVec (hv : Unimod v) : InChart (ofVec v hv) i ↔ IsUnit (v i) :=
  (rep_ofVec _ _).inChart_iff

lemma mul_normVec_ofVec (hv : Unimod v) (hi : IsUnit (v i)) (j : ι) :
    v i * normVec i (ofVec v hv) j = v j :=
  (rep_ofVec _ _).mul_normVec ((inChart_ofVec hv).mpr hi) j

lemma ofVec_eq_iff (hv : Unimod v) (hw : Unimod w) :
    ofVec v hv = ofVec w hw ↔ ∃ u : Rˣ, u • v = w :=
  (rep_ofVec _ _).eq_iff (rep_ofVec _ _)

lemma ofVec_eq_iff_cross (hv : Unimod v) (hw : Unimod w) :
    ofVec v hv = ofVec w hw ↔ ∀ i j, v i * w j = v j * w i :=
  (rep_ofVec _ _).eq_iff_cross (rep_ofVec _ _)

@[simp] lemma map_ofVec (hv : Unimod v) (f : R →+* S) :
    (ofVec v hv).map f = ofVec (f ∘ v) (hv.map f) :=
  ((rep_ofVec _ _).map f).ofVec_eq.symm

end AlgebraicGeometry.PSpace
