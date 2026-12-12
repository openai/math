module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Evaluating polynomials

Given `f : T ⟶ Sp R`, use `f.polyRaw s` to evaluate a polynomial on a
family `s : ι → T.Raw`. For sections of a line bundle, a homogeneous polynomial
gives a section of the corresponding power.

In particular we have `PSpace.poly`, taking values in `(Sp R ⨯ PSpace ι).Raw`, and
`PSpace.chartPoly` for the corresponding functions on an affine chart.
Any function there arises from a homogeneous polynomial.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

variable {T T' : Scheme.{0}} {ι R A : Type} [CommRing R] [CommRing A] {d : ℕ}

namespace Scheme

open MvPolynomial

namespace Hom

/-- Polynomial evaluation on raw sections. -/
def polyRaw (f : T ⟶ Sp R) (s : ι → T.Raw) :
    MvPolynomial ι R →+* T.Raw :=
  eval₂Hom f.spCoord s

variable (f : T ⟶ Sp R) (s : ι → T.Raw)

@[simp] theorem polyRaw_C (a : R) : f.polyRaw s (C a) = f.spCoord a :=
  eval₂_C ..

@[simp] theorem polyRaw_X (i : ι) : f.polyRaw s (X i) = s i :=
  eval₂_X ..

theorem rawMap_polyRaw (g : T' ⟶ T) (p : MvPolynomial ι R) :
    g.rawMap (f.polyRaw s p) =
      (g ≫ f).polyRaw (fun i => g.rawMap (s i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [comp_spCoord]
  | add => simp [*]
  | mul_X => simp [*]

theorem polyRaw_map (a : A →+* R) (p : MvPolynomial ι A) :
    f.polyRaw s (map a p) = (f ≫ Sp.map a).polyRaw s p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [spCoord_comp_map]
  | add => simp [*]
  | mul_X => simp [*]

theorem polyRaw_scale {p : MvPolynomial ι R} (hp : p.IsHomogeneous d) (v : T.Raw) :
    f.polyRaw (fun i => v * s i) p = v ^ d * f.polyRaw s p :=
  PSpace.hom_eval_scale hp _ _ _ (by simp) (by simp)

variable {s} {L : T.Line} {x : T} {p : MvPolynomial ι R}

theorem regAt_polyRaw (hs : ∀ i, T.RegAt x (s i)) (p : MvPolynomial ι R) :
    T.RegAt x (f.polyRaw s p) := by
  induction p using MvPolynomial.induction_on with
  | C => rw [polyRaw_C]; exact f.regAt_spCoord ..
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul_X _ i ha => rw [map_mul, polyRaw_X]; exact ha.mul (hs i)

theorem regAt_polyRaw_hom (hp : p.IsHomogeneous d) (hs : ∀ i, L.RegAt x (s i)) :
    (L ^ d).RegAt x (f.polyRaw s p) := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  have hv : (L ^ d).RegAt x (u ^ d : T.Rawˣ).val := hu.pow d
  rw [hv.frame_iff', ← inv_pow, Units.val_pow_eq_pow_val, ← f.polyRaw_scale _ hp]
  exact f.regAt_polyRaw (fun i => hu.frame_iff'.mp (hs i)) _

theorem reg_polyRaw (hp : p.IsHomogeneous d) (hs : ∀ i, L.Reg (s i)) :
    (L ^ d).Reg (f.polyRaw s p) :=
  fun _ => f.regAt_polyRaw_hom hp fun i => hs i _

end Hom

theorem pt.eval_polyRaw [IsLocalRing A] (x : T.pt A) (f : T ⟶ Sp R)
    (s : ι → T.Raw) (p : MvPolynomial ι R) :
    x.eval (f.polyRaw s p) = eval₂Hom (f.pt x).toRingHom (fun i => x.eval (s i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add => simp [*]
  | mul_X => simp [*]

end Scheme

namespace PSpace

open MvPolynomial

local notation "P" => Sp R ⨯ PSpace ι
local notation "π" => (prod.fst : P ⟶ Sp R)

/-- Homogeneous-coordinate polynomial evaluation on relative projective space. -/
def poly : MvPolynomial ι R →+* (P).Raw :=
  (π).polyRaw (relX _)

@[simp] theorem poly_C (a : R) : poly (C a) = (π).spCoord a :=
  Scheme.Hom.polyRaw_C ..

@[simp] theorem poly_X (i : ι) :
    poly (MvPolynomial.X i) = relX (Sp R) i :=
  Scheme.Hom.polyRaw_X ..

variable {p : MvPolynomial ι R}

theorem reg_poly (hp : p.IsHomogeneous d) :
    (relO1 (Sp R) ι ^ d).Reg (poly p) :=
  (π).reg_polyRaw hp (reg_relX _)

theorem eval_poly [IsLocalRing A] (x : (P).pt A) (p : MvPolynomial ι R) :
    x.eval (poly p) = eval₂Hom ((π).pt x).toRingHom
      (fun i => x.eval (relX _ i)) p :=
  x.eval_polyRaw ..

theorem rawMap_poly (f : T ⟶ P) (p : MvPolynomial ι R) :
    f.rawMap (poly p) = (f ≫ π).polyRaw (fun i => f.rawMap (relX _ i)) p :=
  Scheme.Hom.rawMap_polyRaw ..

theorem prod_lift_rawMap_poly (f : T ⟶ Sp R) (g : T ⟶ PSpace ι) (p : MvPolynomial ι R) :
    (prod.lift f g).rawMap (poly p) = f.polyRaw (fun i => g.rawMap (X i)) p := by
  simp only [rawMap_poly, prod.lift_fst, prod_lift_rawMap_relX]

theorem HasCoords.polyRaw_eq {g : T ⟶ PSpace ι} {s}
    (h : HasCoords g s) (f : T ⟶ Sp R) (hp : p.IsHomogeneous d) :
    f.polyRaw s p = h.unit.val ^ d * (prod.lift f g).rawMap (poly p) := by
  rw [prod_lift_rawMap_poly, ← f.polyRaw_scale _ hp]
  simp only [h.unit_mul]

theorem HasCoords.preimage_poly {g : T ⟶ PSpace ι} {s}
    (h : HasCoords g s) (f : T ⟶ Sp R) (hp : p.IsHomogeneous d) :
    prod.lift f g ⁻¹ᵁ (P).unitOpen (poly p) = T.unitOpen (f.polyRaw s p) := by
  rw [(reg_poly hp).preimage_unitOpen, h.polyRaw_eq f hp,
    T.unitOpen_mul, Scheme.unitOpen_eq_top.mpr (h.unit.isUnit.pow d), top_inf_eq]

theorem poly_map (p : MvPolynomial ι R) (a : R →+* A) :
    poly (map a p) = (prod.map (Sp.map a) (𝟙 (PSpace ι))).rawMap (poly p) := by
  rw [rawMap_poly, prod.map_fst]
  simp only [rawMap_relX, prod.map_snd, Category.comp_id]
  exact Scheme.Hom.polyRaw_map ..

variable (i : ι)
local notation "U" => relChart (Sp R) i

/-- Polynomial evaluation dehomogenized on the affine chart. -/
def chartPoly : MvPolynomial ι R →+* Γ(P, U) :=
  eval₂Hom (((π).appLE ⊤ U le_top).hom.comp Sp.global.toRingHom)
    (relRatio (Sp R) i)

@[simp] theorem chartPoly_X (j : ι) :
    chartPoly i (MvPolynomial.X j) = relRatio (Sp R) i j :=
  eval₂_X ..

theorem chartPoly_C (a : R) :
    chartPoly i (C a) = (π).appLE ⊤ U le_top (Sp.global a) :=
  eval₂_C ..

theorem poly_eq (hp : p.IsHomogeneous d) (x : ↥(P)) (hx : x ∈ U) :
    poly p x = (relX (Sp R) i x) ^ d * (P).germOs _ x hx (chartPoly i p) := by
  refine hom_eval_scale hp ((Pi.evalRingHom _ x).comp poly)
    (((P).germOs _ x hx).comp (chartPoly i)) _ ?_ ?_
  · intro a
    change poly (C a) x = (P).germOs _ x hx (chartPoly i (C a))
    erw [poly_C, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
      Scheme.Hom.mapOs_germOs, chartPoly_C]
    exact ((P).germOs_res (homOfLE le_top) x hx _).symm
  · intro j
    change poly (MvPolynomial.X j) x = _ * (P).germOs _ x hx (chartPoly i _)
    rw [poly_X, chartPoly_X, relX_mul_relRatio]

theorem chartPoly_rename (p : MvPolynomial {j // j ≠ i} R) :
    chartPoly i (rename Subtype.val p) =
      relChartSpecEquiv (CommRingCat.of R) i p := by
  induction p using MvPolynomial.induction_on with
  | C =>
    rw [rename_C, chartPoly_C, relChartSpecEquiv_C]
    rfl
  | add => simp only [map_add, *]
  | mul_X _ _ h => rw [map_mul, rename_X, map_mul, h, chartPoly_X, map_mul, relChartSpecEquiv_X]

theorem chartPoly_surjective :
    Function.Surjective (chartPoly i (R := R)) := by
  intro s
  obtain ⟨p, rfl⟩ := (relChartSpecEquiv (CommRingCat.of R) i).surjective s
  exact ⟨_, chartPoly_rename i p⟩

theorem exists_homogeneous_chartPoly (hp : p.totalDegree ≤ d) :
    ∃ q : MvPolynomial ι R, q.IsHomogeneous d ∧ chartPoly i q = chartPoly i p := by
  refine ⟨∑ k ∈ Finset.range (p.totalDegree + 1),
    MvPolynomial.X i ^ (d - k) * homogeneousComponent k p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun k hk => ?_
    have hk : k ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hp
    have := (isHomogeneous_X_pow i (d-k)).mul (homogeneousComponent_mem k p)
    rwa [Nat.sub_add_cancel hk] at this
  · simp only [map_sum, map_mul, map_pow, chartPoly_X, relRatio_self, one_pow, one_mul]
    rw [← map_sum, sum_homogeneousComponent]

theorem eventually_exists_chartPoly (s : Γ(P, U)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ q : MvPolynomial ι R,
      q.IsHomogeneous n ∧ chartPoly i q = s := by
  obtain ⟨p, rfl⟩ := chartPoly_surjective i s
  exact (Filter.eventually_ge_atTop p.totalDegree).mono fun _ => exists_homogeneous_chartPoly i

theorem exists_chartPoly (s : Γ(P, U)) :
    ∃ n, ∃ q : MvPolynomial ι R, q.IsHomogeneous n ∧ chartPoly i q = s :=
  (eventually_exists_chartPoly i s).exists

end PSpace
end AlgebraicGeometry
