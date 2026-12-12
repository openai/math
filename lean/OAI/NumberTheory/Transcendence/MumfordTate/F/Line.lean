module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space

/-!
# The polynomial Q on a measurement base

Base lemmas common to the crystalline and sheet parts of §F.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Base

open Polynomial

variable (B : Base)

/-- Defines the non-cusp finite punctures. -/
def Q : ℤ[X] := B.shape.choose

def QOver (R : Type*) [CommRing R] : R[X] :=
  B.Q.map (algebraMap ℤ R)

def dOver (R : Type*) [CommRing R] : R[X] :=
  X * B.QOver R

lemma coeff_zero_Q : B.Q.coeff 0 = 1 :=
  B.shape.choose_spec.1

lemma Q_ne_zero : B.Q ≠ 0 :=
  fun h => zero_ne_one (by simpa only [h, coeff_zero] using B.coeff_zero_Q)

lemma dOver_rat : B.dOver ℚ = B.line.d :=
  B.shape.choose_spec.2.symm

variable (R : Type*) [CommRing R]

lemma coeff_zero_QOver : (B.QOver R).coeff 0 = 1 := by
  rw [QOver, coeff_map, coeff_zero_Q, map_one]

lemma QOver_ne_zero [Nontrivial R] : B.QOver R ≠ 0 :=
  fun h => zero_ne_one (by simpa only [h, coeff_zero] using B.coeff_zero_QOver R)

lemma natDegree_QOver_le : (B.QOver R).natDegree ≤ B.Q.natDegree :=
  natDegree_map_le

lemma natDegree_QOver [CharZero R] : (B.QOver R).natDegree = B.Q.natDegree :=
  natDegree_map_eq_of_injective (f := algebraMap ℤ R) Int.cast_injective _

variable {R} {S : Type*} [CommRing S]

lemma QOver_int : B.QOver ℤ = B.Q :=
  Polynomial.map_id

lemma map_QOver (f : R →+* S) :
    (B.QOver R).map f = B.QOver S := by
  rw [QOver, QOver, Polynomial.map_map, Subsingleton.elim (f.comp _) (algebraMap ℤ S)]

lemma map_dOver (f : R →+* S) :
    (B.dOver R).map f = B.dOver S := by
  rw [dOver, dOver, Polynomial.map_mul, Polynomial.map_X, map_QOver]

lemma map_d (f : ℚ →+* S) :
    B.line.d.map f = B.dOver S := by
  rw [← dOver_rat, map_dOver]

lemma Q_eq_of (q : ℤ[X])
    (h : B.line.d = X * q.map (algebraMap ℤ ℚ)) : B.Q = q := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  exact mul_left_cancel₀ X_ne_zero (B.dOver_rat.trans h)

section
variable (R) [Algebra ℚ R]

lemma separable_dOver : (B.dOver R).Separable := by
  rw [← B.map_d (algebraMap ℚ R)]
  exact B.sep.map

lemma separable_QOver : (B.QOver R).Separable :=
  (B.separable_dOver R).of_mul_right

end

/-! ## Ordinary points -/

/-- Point of the punctured line. -/
def Ordinary (z : R) : Prop := IsUnit ((B.dOver R).eval z)

lemma ordinary_iff (z : R) :
    B.Ordinary z ↔ IsUnit z ∧ IsUnit ((B.QOver R).eval z) := by
  rw [Ordinary, dOver, eval_mul, eval_X, IsUnit.mul_iff]

lemma ordinary_iff_eval₂ (f : R →+* S) (z : S) :
    B.Ordinary z ↔ IsUnit ((B.dOver R).eval₂ f z) := by
  rw [← eval_map, map_dOver]
  rfl

lemma ordinary_iff_line (f : ℚ →+* R) (z : R) :
    B.Ordinary z ↔ IsUnit (B.line.d.eval₂ f z) := by
  rw [← eval_map, map_d]
  rfl

variable {B} in
lemma Ordinary.map {z : R} (h : B.Ordinary z) (f : R →+* S) :
    B.Ordinary (f z) := by
  rw [B.ordinary_iff_eval₂ f, eval₂_at_apply]
  exact IsUnit.map f h

/-! ## Punctured coordinate ring -/

variable (R)

/--
Coordinate ring over an arbitrary coefficient ring `R`.
(`B.Coord ℚ` thus canonically identifies with `B.line.R`, via `B.lineEqv`.)

As for localization itself, beware diamonds when specializing the coefficient
ring to ℤ.
-/
def Coord := Localization.Away (B.dOver R)

instance : CommRing (B.Coord R) :=
  inferInstanceAs (CommRing (Localization.Away (B.dOver R)))
instance : Algebra R (B.Coord R) :=
  inferInstanceAs (Algebra R (Localization.Away (B.dOver R)))
instance : Algebra R[X] (B.Coord R) :=
  inferInstanceAs (Algebra R[X] (Localization.Away (B.dOver R)))
instance : IsScalarTower R R[X] (B.Coord R) :=
  inferInstanceAs (IsScalarTower R R[X] (Localization.Away (B.dOver R)))
instance : IsLocalization.Away (B.dOver R) (B.Coord R) :=
  inferInstanceAs (IsLocalization.Away (B.dOver R) (Localization.Away (B.dOver R)))

def t : B.Coord R := algebraMap R[X] _ X

lemma eval₂_t (P : R[X]) :
    P.eval₂ (algebraMap R _) (B.t R) = algebraMap R[X] _ P :=
  eval₂_algebraMap_X P (IsScalarTower.toAlgHom ..)

lemma ordinary_t : B.Ordinary (B.t R) := by
  rw [B.ordinary_iff_eval₂ (algebraMap R _), B.eval₂_t]
  exact IsLocalization.Away.algebraMap_isUnit (B.dOver R)

variable {R}

lemma coord_ext {f g : B.Coord R →+* S}
    (hc : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (ht : f (B.t R) = g (B.t R)) :
    f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (B.dOver R))
  refine Polynomial.ringHom_ext (fun r => ?_) ht
  rw [RingHom.comp_apply, RingHom.comp_apply, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
  exact hc r

def eval (f : R →+* S) (z : S) (hz : B.Ordinary z) :
    B.Coord R →+* S :=
  IsLocalization.Away.lift (B.dOver R) (g := eval₂RingHom f z)
    ((B.ordinary_iff_eval₂ f z).mp hz)

lemma eval_poly (f : R →+* S) (z : S) (hz) (P : R[X]) :
    B.eval f z hz (algebraMap R[X] _ P) = P.eval₂ f z :=
  IsLocalization.Away.lift_eq (g := eval₂RingHom f z) (B.dOver R) _ _

@[simp] lemma eval_algebraMap (f : R →+* S) (z : S) (hz) (r : R) :
    B.eval f z hz (algebraMap R _ r) = f r := by
  rw [IsScalarTower.algebraMap_apply R R[X], eval_poly, Polynomial.algebraMap_eq,
    eval₂_C]

@[simp] lemma eval_t (f : R →+* S) (z : S) (hz) :
    B.eval f z hz (B.t R) = z := by
  rw [t, eval_poly, eval₂_X]

variable {T : Type*} [CommRing T]

lemma comp_eval (g : S →+* T) (f : R →+* S) (z : S) (hz) :
    g.comp (B.eval f z hz) = B.eval (g.comp f) (g z) (hz.map g) := by
  apply B.coord_ext <;> simp

/-! ## Coefficient extension -/

def map (f : R →+* S) : B.Coord R →+* B.Coord S :=
  B.eval ((algebraMap S _).comp f) _ (B.ordinary_t S)

@[simp] lemma map_algebraMap (f : R →+* S) (r : R) :
    B.map f (algebraMap R _ r) = algebraMap S _ (f r) :=
  B.eval_algebraMap _ _ _ _

@[simp] lemma map_t (f : R →+* S) :
    B.map f (B.t R) = B.t S :=
  B.eval_t _ _ _

lemma map_poly (f : R →+* S) (P : R[X]) :
    B.map f (algebraMap R[X] _ P) = algebraMap S[X] _ (P.map f) := by
  rw [map, eval_poly, ← eval₂_map, eval₂_t]

@[simp] lemma map_id : B.map (RingHom.id R) = RingHom.id (B.Coord R) := by
  apply B.coord_ext <;> simp

lemma map_comp (g : S →+* T) (f : R →+* S) :
    B.map (g.comp f) = (B.map g).comp (B.map f) := by
  apply B.coord_ext <;> simp

lemma eval_comp_map (f : R →+* S) (g : S →+* T) (z : T) (hz) :
    (B.eval g z hz).comp (B.map f) = B.eval (g.comp f) z hz := by
  apply B.coord_ext <;> simp

/-! ## Relation to `B.line` -/

def lineEqv : B.Coord ℚ ≃ₐ[ℚ[X]] B.line.R :=
  have : IsLocalization.Away (B.dOver ℚ) B.line.R := by rw [dOver_rat]; infer_instance
  IsLocalization.algEquiv (Submonoid.powers (B.dOver ℚ)) _ _

@[simp] lemma lineEqv_t : B.lineEqv (B.t ℚ) = B.line.t :=
  B.lineEqv.commutes _

@[simp] lemma lineEqv_algebraMap (r : ℚ) :
    B.lineEqv (algebraMap ℚ _ r) = algebraMap ℚ _ r :=
  (B.lineEqv.restrictScalars ℚ).commutes _

@[simp] lemma lineEqv_symm_t : B.lineEqv.symm B.line.t = B.t ℚ :=
  B.lineEqv.symm.commutes _

@[simp] lemma lineEqv_symm_algebraMap (r : ℚ) :
    B.lineEqv.symm (algebraMap ℚ _ r) = algebraMap ℚ _ r :=
  (B.lineEqv.symm.restrictScalars ℚ).commutes _

lemma ordinary_line_t : B.Ordinary B.line.t :=
  B.lineEqv_t ▸ (B.ordinary_t ℚ).map B.lineEqv.toAlgHom.toRingHom

end OAI.NumberTheory.Transcendence.MumfordTate.L.Base
