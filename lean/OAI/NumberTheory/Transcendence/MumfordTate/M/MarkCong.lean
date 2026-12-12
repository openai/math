module

public import OAI.NumberTheory.Transcendence.Geo.Topos.CellH
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Algebra.Polynomial.Div

/-!
# Congruences by one scalar on cohomology

Let `f : X ⟶ₖ Y` be linear, and suppose the action of `t` on its fiber
is a quasi-isomorphism. Then the induced map on cohomology, reduced
modulo `t^n`, is injective. Moreover, it is surjective too if the
NEXT cohomology group of X is noetherian.

Used to lift marks of a closed fiber to the total space, order by order,
without needing flatness/reducedness statements.

`Tied`: congruence condition between an integer class at the center
(a second diagram) and an absolute class with coefficients.
`Centered`: acyclicity for restriction, controlling such congruences.
Then, in a polynomial frame, `Tied.series` gives the expansion of
the center class in that frame (formal, rational when the ground
ring is ℚ), functorial under extension of scalars.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

/-- Congruence modulo `t`. -/
def SmulCong {R A : Type*} [Sub A] [SMul R A] (t : R) (x y : A) : Prop :=
  ∃ z, x - y = t • z

namespace SmulCong
variable {R S A B : Type*} [AddCommGroup A] [AddCommGroup B]
  {x y z x' y' : A} {t : R} {s : S} {m n : ℕ}

section
variable [SMul R A]

lemma map_of [SMul S B] (h : SmulCong t x y)
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) (hf : ∀ a, f (t • a) = s • f a) :
    SmulCong s (f x) (f y) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨f z, by rw [← map_sub, hz, hf]⟩

lemma eq_of (h : SmulCong t x y) (ht : ∀ z : A, t • z = 0) : x = y :=
  let ⟨_, hz⟩ := h
  sub_eq_zero.mp (hz.trans (ht _))

end

variable [CommRing R] [Module R A]

@[simp, refl] lemma refl (x : A) : SmulCong t x x :=
  ⟨0, by simp⟩

@[symm] lemma symm (h : SmulCong t x y) : SmulCong t y x := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [smul_neg, ← hz, neg_sub]⟩

lemma trans (h : SmulCong t x y) (g : SmulCong t y z) : SmulCong t x z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := g
  exact ⟨w + v, by rw [smul_add, ← hw, ← hv, sub_add_sub_cancel]⟩

lemma add (h : SmulCong t x y) (g : SmulCong t x' y') :
    SmulCong t (x + x') (y + y') := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := g
  exact ⟨w + v, by rw [smul_add, ← hw, ← hv]; abel⟩

lemma smul (h : SmulCong t x y) (r : R) : SmulCong t (r • x) (r • y) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨r • z, by rw [← smul_sub, hz, smul_comm]⟩

lemma of_dvd (h : SmulCong t x y) {u : R} (d : u ∣ t) : SmulCong u x y := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨v, rfl⟩ := d
  exact ⟨v • z, hz.trans (mul_smul ..)⟩

lemma pow_mono (h : SmulCong (t ^ n) x y) (hm : m ≤ n) : SmulCong (t ^ m) x y :=
  h.of_dvd (pow_dvd_pow _ hm)

lemma map [Module R B] (h : SmulCong t x y) (f : A →ₗ[R] B) :
    SmulCong t (f x) (f y) :=
  h.map_of f (map_smul f _)

lemma iff_dvd {a b : R} : SmulCong t a b ↔ t ∣ a - b := Iff.rfl

lemma dvd {a b : R} (h : SmulCong t a b) : t ∣ a - b := h

end SmulCong

namespace Cx.Hom
variable {R : Type*} [CommRing R] {X : Cx} {Y : Cx}
  [X.Scalar R] [Y.Scalar R] {f : X ⟶ₖ Y} {t : R} {i : ℤ}

/-- A linear map with `t` acting invertibly on the cohomology of the fiber. -/
def SmulLocal (f : X ⟶ₖ Y) (t : R) : Prop :=
  ∃ _ : Fact (f.Linear R), ((fiber f).smulMap t).Qiso

lemma smulLocal_of_map (lin : f.Linear R)
    (w : f.comp (X.smulMap t) = (Y.smulMap t).comp f)
    (h : (fiber.map _ _ w).Qiso) : f.SmulLocal t := by
  let : Fact (f.Linear R) := ⟨lin⟩
  refine ⟨inferInstance, ?_⟩
  exact h

namespace SmulLocal

lemma linear (h : f.SmulLocal t) : f.Linear R :=
  h.choose.out

lemma pow (h : f.SmulLocal t) (n : ℕ) : f.SmulLocal (t ^ n) := by
  obtain ⟨inst, h⟩ := h
  refine ⟨inst, fun i => ?_⟩
  change Function.Bijective (fun x : (fiber f).H i => t ^ n • x)
  induction n with
  | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
  | succ n ih =>
    simp only [pow_succ, mul_smul]
    exact ih.comp (h i)

lemma reflects (h : f.SmulLocal t) {x y : X.H i}
    (hc : SmulCong t (f.H i x) (f.H i y)) :
    SmulCong t x y := by
  obtain ⟨lin, h⟩ := h
  obtain ⟨z, hz⟩ := hc
  rw [← map_sub] at hz
  have les := fiber.les f
  have dz : fiber.δ f rfl z = 0 := by
    apply (h (i+1)).1
    rw [map_zero, smulMap_H_apply, ← fiber.δ_smul, ← hz]
    exact (les.right rfl).apply_apply_eq_zero _
  obtain ⟨b, rfl⟩ := (les.right rfl z).mp dz
  have hh : f.H i (x - y - t • b) = 0 := by
    rw [map_sub, lin.out.H_smul, hz, sub_self]
  obtain ⟨w, hw⟩ := (les.mid i _).mp hh
  obtain ⟨v, rfl⟩ := (h i).2 w
  rw [smulMap_H_apply, fiber.linear_π.H_smul] at hw
  exact ⟨(fiber.π f).H i v + b, by rw [smul_add, hw, sub_add_cancel]⟩

private lemma torsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [IsNoetherian R B]
    (surj : Function.Surjective (fun a : A => t • a))
    (g : A →ₗ[R] B) (a : A) (ha : g (t • a) = 0) :
    g a = 0 := by
  let m : g.range →ₗ[R] g.range := t • LinearMap.id
  have hm : Function.Surjective m := by
    rintro ⟨x, b, rfl⟩
    obtain ⟨c, rfl⟩ := surj b
    exact ⟨g.rangeRestrict c, Subtype.ext (g.map_smul _ _).symm⟩
  suffices g.rangeRestrict a = 0 from congrArg Subtype.val this
  apply IsNoetherian.injective_of_surjective_endomorphism m hm
  rw [map_zero]
  exact Subtype.ext ((g.map_smul _ _).symm.trans ha)

lemma lifts (h : f.SmulLocal t) [IsNoetherian R (X.H (i+1))]
    (y : Y.H i) :
    ∃ x : X.H i, SmulCong t (f.H i x) y := by
  obtain ⟨lin, h⟩ := h
  have surj : Function.Surjective (fun a : (fiber f).H (i+1) => t • a) := (h _).2
  have les := fiber.les f
  obtain ⟨z, hz⟩ := surj (fiber.δ f rfl y)
  change t • z = _ at hz
  have hzero : (fiber.π f).H (i+1) z = 0 := by
    apply torsion surj ((fiber.π f).HLinear fiber.linear_π _)
    rw [HLinear_apply, hz]
    exact (les.left rfl).apply_apply_eq_zero _
  obtain ⟨b, rfl⟩ := (les.left (i := i) rfl z).mp hzero
  have dy : fiber.δ f rfl (y - t • b) = 0 := by
    rw [map_sub, fiber.δ_smul, hz, sub_self]
  obtain ⟨x, hx⟩ := (les.right rfl _).mp dy
  exact ⟨x, -b, by rw [hx, smul_neg]; abel⟩

end SmulLocal
end Cx.Hom
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J}
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs U}

namespace Coeffs

/-- A map from constant integers. -/
abbrev UnitMark (A : Coeffs S) := (S.constants ℤ).Hom A

namespace Arrow

/-- The arrow commutes with unit marks. -/
def Aligned (u : A.Arrow B) (e : A.UnitMark) (d : B.UnitMark) : Prop :=
  u.comp e.arrow = d.arrow.comp (const u.base (.id _))

variable {u : A.Arrow B} {v : B.Arrow C}
variable {e : A.UnitMark} {d : B.UnitMark} {k : C.UnitMark}

lemma aligned_id (e : A.UnitMark) : (id A).Aligned e e := by
  simp [Aligned]

lemma Aligned.comp (hv : v.Aligned d k) (hu : u.Aligned e d) :
    (v.comp u).Aligned e k := by
  unfold Aligned at *
  rw [comp_assoc, hu, ← comp_assoc, hv, comp_assoc, ← const_comp, Cx.Hom.id_comp]
  rfl

lemma Aligned.of_comp (h : (v.comp u).Aligned e k) (hu : u.Aligned e d) :
    v.Aligned d k := by
  unfold Aligned at *
  apply (isPull_const_id u.base _).cancel
  · simp
  · rw [comp_assoc, ← hu, ← comp_assoc, h, comp_assoc, ← const_comp, Cx.Hom.id_comp]
    rfl

lemma aligned_hom {B : Coeffs S} (v : A.Hom B)
    {d : B.UnitMark} (h : v.comp e = d) : v.arrow.Aligned e d := by
  simp [Aligned, ← h]

lemma aligned_of_stalk (u : A.Arrow B) (e : A.UnitMark) (d : B.UnitMark)
    (h : ∀ i p, ((u.app i).app p).comp ((e.app i).app ((u.app i).base p)) =
      (d.app i).app p) :
    u.Aligned e d := by
  unfold Aligned
  ext i
  exact CxSh.Arrow.ext
    (((u.app i).base.id_comp).trans ((u.app i).base.comp_id).symm)
    (fun p => heq_of_eq ((h i p).trans (Cx.Hom.comp_id ((d.app i).app p)).symm))

def unitMark (u : A.Arrow B) (e : A.UnitMark) : B.UnitMark :=
  (isPull_const_id u.base (Cx.single 0 ℤ)).descend (u.comp e.arrow) (by simp)

lemma aligned_unitMark (u : A.Arrow B) (e : A.UnitMark) :
    u.Aligned e (u.unitMark e) :=
  (IsPull.descend_comp ..).symm

lemma Aligned.hcell (h : u.Aligned e d) {W : Cell J} {i : ℤ} (x : S.hcellZ W i) :
    u.hcell W i (e.hcell W i x) = d.hcell W i (u.base.hcellZ W i x) := by
  rw [← Hom.hcell_arrow e, ← Hom.hcell_arrow d]
  exact hcell_square h W i x

end Arrow
end Coeffs

variable {R : Type*} [CommRing R]
variable {W : Cell J} {i : ℤ}

namespace MumfordTate.M

variable [A.Scalar R]
variable {e : A.UnitMark} {d : B.UnitMark} {g : U.Map S}
variable {z : U.hcellZ W i} {x y : A.hcell W i} {t : R}

/-- Tied to the constant class `z` along `g`, modulo `t`. -/
def Tied (g : U.Map S) (e : A.UnitMark) (t : R) (z : U.hcellZ W i) (x : A.hcell W i) : Prop :=
  SmulCong t ((g.pullArrow A).hcell W i x) (((g.pullArrow A).unitMark e).hcell W i z)

namespace Tied

lemma of_dvd (h : Tied g e t z x) {s : R} (h' : s ∣ t) : Tied g e s z x :=
  SmulCong.of_dvd h h'

lemma congr (h : Tied g e t z x) (k : SmulCong t y x) : Tied g e t z y :=
  (k.map_of _ ((g.linear_pullArrow A).hcell_smul W i t)).trans h

lemma unit (g : U.Map S) (e : A.UnitMark) (t : R) (z : S.hcellZ W i) :
    Tied g e t (g.hcellZ W i z) (e.hcell W i z) := by
  unfold Tied
  rw [((g.pullArrow A).aligned_unitMark e).hcell, g.pullArrow_base]

section

variable {R' : Type*} [CommRing R'] {σ : R →+* R'}
variable [B.Scalar R']

/-- Specializing a tied class along maps to the center. -/
lemma specialize (h : Tied g e t z x) (u : A.Arrow B) (a : T.Map U)
    (eqn : u.base = g.comp a) (hu : u.Aligned e d) (hσ : u.Semilinear σ) :
    SmulCong (σ t) (u.hcell W i x) (d.hcell W i (a.hcellZ W i z)) := by
  let v := (g.isPull_pullArrow A).factor u a eqn
  have base : v.base = a := rfl
  have comp : v.comp (g.pullArrow A) = u :=
    (g.isPull_pullArrow A).factor_comp ..
  have hv : v.Aligned ((g.pullArrow A).unitMark e) d :=
    Coeffs.Arrow.Aligned.of_comp (by rw [comp]; exact hu)
      ((g.pullArrow A).aligned_unitMark e)
  have lin : v.Semilinear σ :=
    (g.isPull_pullArrow A).factor_semilinear _ _ _ (g.linear_pullArrow A) hσ
  have k := SmulCong.map_of h (v.hcell W i) (lin.hcell_smul W i t)
  rw [hv.hcell, base, ← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp, comp] at k
  exact k

variable {V : Sites J}

/-- Mapping a tied class to a tied class. -/
lemma map (h : Tied g e t z x) (u : A.Arrow B) (k : V.Map T) (a : V.Map U)
    (eqn : u.base.comp k = g.comp a) (hu : u.Aligned e d) (hσ : u.Semilinear σ) :
    Tied k d (σ t) (a.hcellZ W i z) (u.hcell W i x) := by
  unfold Tied
  rw [← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp]
  exact h.specialize _ _ eqn (((k.pullArrow B).aligned_unitMark d).comp hu)
    ((k.linear_pullArrow B).semi.comp hσ)

end

lemma map_hom {D : Coeffs S} [D.Scalar R]
    (h : Tied g e t z x) (u : A.Hom D) {d : D.UnitMark}
    (hu : u.arrow.Aligned e d) (lin : u.Linear R) :
    Tied g d t z (u.hcell W i x) := by
  have k := h.map u.arrow g (.id U) (by simp) hu lin.arrow.semi
  rw [Sites.Map.hcellZ_id, u.hcell_arrow] at k
  exact k

/-- A tied conclusion follows from specializing along a cartesian arrow. -/
lemma of_pull [C.Scalar R] (u : A.Arrow C) (eqn : u.base = g)
    (hu : u.IsPull) (lin : u.Linear R) {k : C.UnitMark} (a : u.Aligned e k)
    (h : SmulCong t (u.hcell W i x) (k.hcell W i z)) :
    Tied g e t z x := by
  let v := hu.descend (g.pullArrow A) eqn.symm
  have comp : v.arrow.comp u = g.pullArrow A :=
    hu.descend_comp _ _
  have hv : v.arrow.Aligned k ((g.pullArrow A).unitMark e) :=
    Coeffs.Arrow.Aligned.of_comp
      (by rw [comp]; exact (g.pullArrow A).aligned_unitMark e) a
  have vl : v.Linear R :=
    hu.descend_linear _ _ lin (g.linear_pullArrow A)
  have hh := h.map_of _ (vl.arrow.hcell_smul W i t)
  rw [hv.hcell, v.arrow_base, Sites.Map.hcellZ_id,
    ← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp, comp] at hh
  exact hh

end Tied

/-- Acyclicity away from a center modulo `t`, for a complex of coefficients
on a diagram. -/
def Centered (g : U.Map S) (A : Coeffs S) [A.Scalar R] (t : R) (W : Cell J) : Prop :=
  (W.cohNat (g.pullArrow A).rg).SmulLocal t

namespace Centered

lemma pow (h : Centered g A t W) (n : ℕ) : Centered g A (t ^ n) W :=
  Cx.Hom.SmulLocal.pow h n

lemma reflects (h : Centered g A t W)
    (hx : Tied g e t z x) (hy : Tied g e t z y) : SmulCong t x y :=
  Cx.Hom.SmulLocal.reflects h (SmulCong.trans hx (SmulCong.symm hy))

lemma lifts (h : Centered g A t W) (e : A.UnitMark)
    (z : U.hcellZ W i) [IsNoetherian R (A.hcell W (i+1))] :
    ∃ x, Tied g e t z x :=
  Cx.Hom.SmulLocal.lifts h _

end Centered

end MumfordTate.M
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open CategoryTheory Polynomial
open Module (Basis)

/-! ## The marked series in a polynomial frame -/

variable {R R' : Type*} [CommRing R] [CommRing R']
variable {M : Type*} [AddCommGroup M] [Module R[X] M]
variable {ι : Type*}

namespace PolynomialFrame

variable (b : Basis ι R[X] M) {x y : M} {j n : ℕ}

lemma coeff_congr (h : SmulCong ((X : R[X])^n) x y) (i : ι) (hj : j < n) :
    (b.repr x i).coeff j = (b.repr y i).coeff j := by
  have := X_pow_dvd_iff.mp (h.map (b.coord i)).dvd j hj
  rw [coeff_sub, sub_eq_zero] at this
  exact this

variable [Fintype ι]

def jet (v : ι → PowerSeries R) (n : ℕ) : M :=
  ∑ i, PowerSeries.trunc n (v i) • b i

lemma repr_jet (v : ι → PowerSeries R) (n : ℕ) (i : ι) :
    b.repr (jet b v n) i = PowerSeries.trunc n (v i) := by
  classical
  simp [jet, map_sum, Finsupp.single_apply]

lemma coeff_jet (v : ι → PowerSeries R) (i : ι) (hj : j < n) :
    (b.repr (jet b v n) i).coeff j = PowerSeries.coeff j (v i) := by
  rw [repr_jet, PowerSeries.coeff_trunc, ite_eq_left hj]

lemma congr_of_coeff
    (h : ∀ i j, j < n → (b.repr x i).coeff j = (b.repr y i).coeff j) :
    SmulCong ((X : R[X])^n) x y := by
  have d (i) : X ^ n ∣ b.repr (x - y) i :=
    X_pow_dvd_iff.mpr fun j hj => by simp [h i j hj]
  choose c hc using d
  refine ⟨∑ i, c i • b i, ?_⟩
  rw [Finset.smul_sum]
  simp_rw [← mul_smul, ← hc]
  rw [b.sum_repr]

end PolynomialFrame

open PolynomialFrame

variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J}
variable {A : Coeffs S} [A.Scalar R[X]]
variable {W : Cell J} {i : ℤ}

namespace Tied

variable (g : U.Map S) (e : A.UnitMark) (z : U.hcellZ W i)
variable (b : Basis ι R[X] (A.hcell W i))

open Classical in
def lift (R : Type*) [CommRing R] [A.Scalar R[X]] (n : ℕ) : A.hcell W i :=
  if h : ∃ x, Tied g e ((X : R[X]) ^ n) z x then h.choose else 0

/-- The formal class in a polynomial frame. -/
def series (k : ι) : PowerSeries R :=
  PowerSeries.mk fun j => (b.repr (lift g e z R (j+1)) k).coeff j

variable [IsNoetherian R[X] (A.hcell W (i+1))]
variable (hc : Centered g A (X : R[X]) W)
include hc

lemma lift_spec (n : ℕ) : Tied g e ((X : R[X]) ^ n) z (lift g e z R n) := by
  have h := (hc.pow n).lifts e z
  rw [lift, dite_eq_left h]
  exact h.choose_spec

lemma coeff_series {j n : ℕ} {x}
    (hx : Tied g e ((X : R[X]) ^ n) z x) (k : ι) (hj : j < n) :
    PowerSeries.coeff j (series g e z b k) = (b.repr x k).coeff j := by
  have h := (hc.pow (j+1)).reflects (lift_spec g e z hc (j+1))
    (hx.of_dvd (pow_dvd_pow _ hj))
  rw [series, PowerSeries.coeff_mk]
  exact coeff_congr b h k (Nat.lt_succ_self _)

theorem jet_series [Fintype ι] (n : ℕ) :
    Tied g e ((X : R[X]) ^ n) z (jet b (series g e z b) n) := by
  have h := lift_spec g e z hc n
  apply h.congr
  apply congr_of_coeff b
  intro k j hj
  rw [coeff_jet _ _ _ hj, coeff_series _ _ _ _ hc h _ hj]

end Tied

namespace PolynomialFrame

variable {N : Type*} [AddCommGroup N] [Module R'[X] N]

lemma coeff_frame [Fintype ι] {b : Basis ι R[X] M} {d : Basis ι R'[X] N}
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (σ : R →+* R')
    (hf : ∀ c x, f (c • x) = mapRingHom σ c • f x)
    (h : ∀ k, f (b k) = d k) (x) (k : ι) (j : ℕ) :
    (d.repr (f x) k).coeff j = σ ((b.repr x k).coeff j) := by
  classical
  suffices d.repr (f x) k = mapRingHom σ (b.repr x k) by
    simp [this]
  conv => lhs; rw [← b.sum_repr x, _root_.map_sum f]
  simp [map_sum, hf, h, Finsupp.single_apply]

end PolynomialFrame

variable {V : Sites J} {B : Coeffs T} [B.Scalar R'[X]]

namespace Tied

theorem series_map [Fintype ι]
    [IsNoetherian R[X] (A.hcell W (i+1))]
    [IsNoetherian R'[X] (B.hcell W (i+1))]
    {g : U.Map S} {e : A.UnitMark} {z : U.hcellZ W i}
    {g' : V.Map T} {d : B.UnitMark} {z' : V.hcellZ W i}
    {b : Basis ι R[X] (A.hcell W i)}
    {c : Basis ι R'[X] (B.hcell W i)}
    (hc : Centered g A (X : R[X]) W) (hc' : Centered g' B (X : R'[X]) W)
    (u : A.Arrow B) (a : V.Map U) (σ : R →+* R')
    (eqn : u.base.comp g' = g.comp a) (hu : u.Aligned e d)
    (lin : u.Semilinear (mapRingHom σ))
    (hz : a.hcellZ W i z = z')
    (hb : ∀ k, u.hcell W i (b k) = c k)
    (k : ι) :
    series g' d z' c k = PowerSeries.map σ (series g e z b k) := by
  ext j
  obtain ⟨x, hx⟩ := (hc.pow (j+1)).lifts e z
  have h := hx.map u g' a eqn hu lin
  rw [hz, _root_.map_pow, show mapRingHom σ X = X from map_X σ] at h
  rw [coeff_series _ _ _ _ hc' h k (Nat.lt_succ_self _), PowerSeries.coeff_map,
      coeff_series _ _ _ _ hc hx k (Nat.lt_succ_self _)]
  exact coeff_frame _ _ (lin.hcell_smul W i) hb x k j

end Tied
end OAI.NumberTheory.Transcendence.MumfordTate.M
