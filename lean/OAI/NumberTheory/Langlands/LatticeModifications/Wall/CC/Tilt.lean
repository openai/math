module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Auger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakGeo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Waypoints generic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space

variable {A B : R.Alg}

lemma perfectPoint (p : PrimeSpectrum A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B) (q : PrimeSpectrum B),
      q.asIdeal = ⊥ ∧ (∀ r, r = q) ∧ primeMap φ q = p := by
  let K := p.asIdeal.ResidueField
  let L := AlgebraicClosure K
  have : CharP L R.p := .of_ringHom_of_ne_zero (algebraMap R.k L) _ (Fact.out : R.p.Prime).ne_zero
  refine ⟨CommAlgCat.of R.k L,inferInstanceAs (PerfectRing L R.p),
    CommAlgCat.ofHom ((IsScalarTower.toAlgHom R.k K L).comp
      (IsScalarTower.toAlgHom R.k A K)), (⊥ : PrimeSpectrum L),rfl, fun r => Subsingleton.elim (α:=PrimeSpectrum L) r _,?_⟩
  ext x
  change algebraMap K L (algebraMap A K x) = 0 ↔ _
  rw [map_eq_zero]
  exact Ideal.algebraMap_residueField_eq_zero

@[elab_as_elim]
lemma byPerfect {X : Space R.k} {P : X.Pt → Prop}
    (h : ∀ {A : R.Alg} [PerfectRing A R.p] (x : X A) q, (∀ r, r = q) → P (point x q)) :
    ∀ p, P p := by
  rintro ⟨A,x,p⟩
  obtain ⟨_,_,φ,q,-,eq,rfl⟩ := perfectPoint (R:=R) p
  change P (point x (primeMap φ q))
  rw [← point_map]
  exact h _ _ eq

lemma generic_point (x : R.line A) (p) :
    point x p ∈ R.generic ↔ proj A x ∉ p.asIdeal := by
  constructor
  · intro h m
    obtain ⟨B,_,φ,q,eq,-,rfl⟩ := perfectPoint (R:=R) p
    have z : R.line.map φ x = (0 : R.Coord B) := proj_inj (by
      rw [proj_map,map_zero]
      exact (eq.le m : φ (proj A x) ∈ (⊥ : Ideal B)))
    rw [← point_map,z] at h
    exact h ⟨point (X:=pt R.k) () q,rfl⟩
  rintro m ⟨q,e⟩
  let V : R.line.Pt → Prop := Pt.lift (fun z p => proj _ z ∈ p.asIdeal)
    (by intros; rw [proj_map]; rfl)
  apply m
  change V (point x p)
  rw [← e]
  cases q with
  | point A _ p =>
    change proj A 0 ∈ p.asIdeal
    rw [map_zero]
    exact Ideal.zero_mem _

lemma generic_open : IsOpen R.generic := by
  refine (pt_isOpen _).mpr (fun _ x => ?_)
  convert PrimeSpectrum.isOpen_basicOpen (a:=proj _ x) using 1
  exact Set.ext (generic_point x)

set_option backward.isDefEq.respectTransparency.types false in
lemma generic_unit (x : R.Coord A) :
    (∀ p, point (X:=R.line) x p ∈ R.generic) ↔ IsUnit x := by
  simp_rw [generic_point]
  constructor
  · intro h
    apply core.isUnit_of_proj
    change IsUnit (proj A x)
    by_contra hn
    obtain ⟨I,hi,m⟩ := exists_max_ideal_of_mem_nonunits (a:=proj A x) hn
    exact h ⟨I,inferInstance⟩ m
  intro h p m
  exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem m (h.map (proj A)))

variable (f : Fan S)

/-- Vector dilation. -/
def tilt (a : R.Coord A) (v : Vec S A) : Vec S A :=
  lace fun i j => a ^ (f.b i : ℕ) * row v i j

lemma tilt_mul (a b : R.Coord A) (v : Vec S A) :
    tilt f a (tilt f b v) = tilt f (a*b) v := by
  apply row_ext; intro i; funext j
  simp [tilt,row_lace,mul_pow,mul_assoc]

lemma tilt_one (v : Vec S A) : tilt f 1 v = v := by
  apply row_ext; intro i; funext j
  simp [tilt,row_lace]

lemma tilt_map (φ : A ⟶ B) (a : R.Coord A) (v : Vec S A) :
    (R.meadow S.Rung).map φ (tilt f a v) =
      tilt f (R.line.map φ a) ((R.meadow S.Rung).map φ v) := by
  apply row_ext; intro i; funext j
  change (core.map _ φ).hom (row (tilt _ _ _) i j) = _
  simp only [tilt,row_lace,map_mul,map_pow]
  rfl

def untwist (x : R.Coord A) (v : Vec S A) : Vec S A :=
  tilt f (Ring.inverse (f.sprout x)) v

def sail (x : R.Coord A) (v : Vec S A) : f.land A :=
  f.meadow.app (untwist f x v)

def beacon (x : R.Coord A) (v : Vec S A) : S.LandVec A :=
  landVec (proj A (f.sprout x)) (fun i j => proj A (row v i j))

variable {x : R.Coord A}

lemma sprout_unit (hx : IsUnit x) : IsUnit (f.sprout x) :=
  (isUnit_pow_iff f.P_pos.ne').mp (by rwa [f.sprout_pow])

lemma untwist_map (φ : A ⟶ B) (hx : IsUnit x) (v : Vec S A) :
    (R.meadow S.Rung).map φ (untwist f x v) =
      untwist f (R.line.map φ x) ((R.meadow S.Rung).map φ v) := by
  rw [untwist,tilt_map]
  change tilt f ((core.map R.p φ).hom _) _ = _
  let p := (core.map R.p φ).hom
  have eq : p (Ring.inverse (f.sprout x)) = Ring.inverse (p (f.sprout x)) := by
    apply ((sprout_unit f hx).map p).mul_right_inj.mp
    rw [← map_mul, Ring.mul_inverse_cancel _ (sprout_unit f hx), map_one,
      Ring.mul_inverse_cancel _ ((sprout_unit f hx).map p)]
  erw [eq,sprout_map]
  rfl

lemma sail_map (φ : A ⟶ B) (hx : IsUnit x) (v : Vec S A) :
    f.land.map φ (sail f x v) =
      sail f (R.line.map φ x) ((R.meadow S.Rung).map φ v) := by
  erw [sail,← f.meadow.naturality,untwist_map f φ hx]; rfl

lemma sail_rep (hx : IsUnit x) (v : Vec S A) :
    f.Represents (beacon f x v) (sail f x v) := by
  have e := Ring.mul_inverse_cancel _ (sprout_unit f hx)
  have rep := (f.represents_meadow (untwist f x v)).scale
    ((sprout_unit f hx).map (proj A))
  refine (congrArg (fun z => f.Represents z (sail f x v)) ?_).mpr rep
  apply land_ext
  · exact (mul_one _).symm
  intro i j
  rw [beacon,landCoord_vec,landCoord_scale,landCoord_vec]
  change _ = _ * proj A (row (untwist f x v) i j)
  rw [untwist,tilt,row_lace,← map_pow,← map_mul,← mul_assoc,← mul_pow,e,one_pow,one_mul]

lemma sail_eq [PerfectRing A R.p] (hx : IsUnit x) (v : Vec S A) (y : f.land A) :
    f.Represents (beacon f x v) y ↔ y = sail f x v :=
  ⟨fun h => (perfection.proj_bijective R.p).1
    (h.eq.symm.trans (sail_rep f hx v).eq), by rintro rfl; exact sail_rep f hx v⟩

lemma beacon_map (φ : A ⟶ B) (t : R.Coord A) (v : Vec S A) :
    (beacon f t v).map φ rfl = beacon f (R.line.map φ t) ((R.meadow S.Rung).map φ v) := by
  apply land_ext
  · refine (proj_map φ (show R.Coord A from f.sprout t)).symm.trans
      (congrArg (proj B) (sprout_map f (core.map _ φ).hom t))
  · intro i j
    erw [landCoord_map,beacon,beacon,landCoord_vec,landCoord_vec]
    exact (proj_map ..).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
