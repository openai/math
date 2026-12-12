import Mathlib.RingTheory.PowerSeries.Inverse
import OAI.RepresentationTheory.Algebraic.Adjoint

/-!
Regular coordinates and dilation on groups of two-by-two matrix jets.
-/

/-! Coefficient calculus & regularity of formal series. -/

namespace OAI.RepresentationTheory.Graded.GL2Jet

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

abbrev Series := PowerSeries ℂ

abbrev MatrixSeries := MatrixTwo Series

abbrev InvertibleSeries := MatrixSeriesˣ

abbrev T := Seriesˣ

open PowerSeries hiding X

/-- Matrix constant term. -/
def constantCoeff : MatrixSeries →+* M := _root_.PowerSeries.constantCoeff.mapMatrix
/-- Constant matrix series. -/
def constantMatrix : M →+* MatrixSeries := C.mapMatrix

theorem constantCoeff_apply (D : MatrixSeries) (i j : Fin 2) :
    constantCoeff D i j = _root_.PowerSeries.constantCoeff (D i j) := rfl

theorem constantMatrix_apply (D : M) (i j : Fin 2) :
    constantMatrix D i j = C (D i j) := rfl

@[simp] theorem constantCoeff_constantMatrix (D : M) : constantCoeff (constantMatrix D) = D := by
  ext; simp [constantCoeff_apply, constantMatrix_apply]

@[simp] theorem constantCoeff_e (i j : Fin 2) :
    constantCoeff (matrixUnit i j) = matrixUnit i j := map_e _ _ _

@[simp] theorem constantMatrix_e (i j : Fin 2) :
    constantMatrix (matrixUnit i j) = matrixUnit i j := map_e _ _ _

theorem isUnit_iff_constantCoeff (D : MatrixSeries) : IsUnit D ↔ IsUnit (constantCoeff D) := by
  rw [Matrix.isUnit_iff_isUnit_det, _root_.PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
    ← Matrix.isUnit_iff_isUnit_det]
  rfl

def coeff (n : ℕ) : MatrixSeries →ₗ[ℂ] M := (_root_.PowerSeries.coeff n).mapMatrix

theorem coeff_apply (n : ℕ) (D : MatrixSeries) (i j : Fin 2) :
    coeff n D i j = _root_.PowerSeries.coeff n (D i j) := rfl

theorem ext_atN {D E : MatrixSeries} (h : ∀ n, coeff n D = coeff n E) : D = E := by
  ext i j n
  exact congrArg (fun m => m i j) (h n)

@[simp] theorem coeff_zero (D : MatrixSeries) : coeff 0 D = constantCoeff D := by
  ext; rw [coeff_apply, constantCoeff_apply, coeff_zero_eq_constantCoeff]

theorem coeff_constantMatrix (n : ℕ) (D : M) :
    coeff n (constantMatrix D) = if n = 0 then D else 0 := by
  ext; rw [coeff_apply, constantMatrix_apply, coeff_C]; split <;> rfl

theorem coeff_smul (n : ℕ) (s : Series) (D : MatrixSeries) :
    coeff n (s • D) =
      ∑ p ∈ Finset.antidiagonal n, _root_.PowerSeries.coeff p.1 s • coeff p.2 D := by
  ext
  simp [coeff_apply, _root_.PowerSeries.coeff_mul, Matrix.sum_apply]

theorem coeff_mul (n : ℕ) (D E : MatrixSeries) :
    coeff n (D * E) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 D * coeff p.2 E := by
  ext
  simp only [Matrix.sum_apply, coeff_apply, Matrix.mul_apply, map_sum, _root_.PowerSeries.coeff_mul]
  rw [Finset.sum_comm]

theorem coeff_constantMatrix_mul (n : ℕ) (B : M) (D : MatrixSeries) :
    coeff n (constantMatrix B * D) = B * coeff n D := by
  ext
  simp only [coeff_apply, Matrix.mul_apply, map_sum, constantMatrix_apply, coeff_C_mul]

theorem coeff_mul_constantMatrix (n : ℕ) (D : MatrixSeries) (B : M) :
    coeff n (D * constantMatrix B) = coeff n D * B := by
  ext
  simp only [coeff_apply, Matrix.mul_apply, map_sum, constantMatrix_apply, coeff_mul_C]

def base : InvertibleSeries →* G := Units.map constantCoeff.toMonoidHom

def constantUnit : G →* InvertibleSeries := Units.map constantMatrix.toMonoidHom

@[simp] theorem base_val (p : InvertibleSeries) : (base p).val = constantCoeff p.val := rfl

@[simp] theorem constantUnit_val (g : G) : (constantUnit g).val = constantMatrix g.val := rfl

@[simp] theorem base_constantUnit (g : G) : base (constantUnit g) = g :=
  Units.ext (constantCoeff_constantMatrix _)

theorem constantCoeff_Ad (p : InvertibleSeries) (D : MatrixSeries) :
    constantCoeff (Ad p D) = Ad (base p) (constantCoeff D) := by
  rw [Ad_apply, Ad_apply, map_mul, map_mul]; rfl

theorem constantMatrix_Ad (g : G) (B : M) :
    constantMatrix (Ad g B) = Ad (constantUnit g) (constantMatrix B) := by
  rw [Ad_apply, Ad_apply, map_mul, map_mul]; rfl

theorem coeff_Ad_constantUnit (n : ℕ) (g : G) (D : MatrixSeries) :
    coeff n (Ad (constantUnit g) D) = Ad g (coeff n D) := by
  change coeff n (constantMatrix _ * D * constantMatrix _) = _
  rw [coeff_mul_constantMatrix, coeff_constantMatrix_mul]; rfl

def torBase : T →* ℂˣ := Units.map _root_.PowerSeries.constantCoeff.toMonoidHom

def torConstantUnit : ℂˣ →* T := Units.map C.toMonoidHom

@[simp] theorem torBase_val (t : T) :
    (torBase t).val = _root_.PowerSeries.constantCoeff t.val := rfl

@[simp] theorem torConstantUnit_val (z : ℂˣ) : (torConstantUnit z).val = C z.val := rfl

@[simp] theorem torBase_torConstantUnit (z : ℂˣ) : torBase (torConstantUnit z) = z := by
  ext; simp

theorem base_pinch (t : T) : base (diagFirst t) = diagFirst (torBase t) := by
  apply Units.ext
  simp only [base_val, diagFirst_val, torBase_val]
  ext i j; rw [constantCoeff_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem constantUnit_pinch (z : ℂˣ) :
    constantUnit (diagFirst z) = diagFirst (torConstantUnit z) := by
  apply Units.ext
  simp only [constantUnit_val, diagFirst_val, torConstantUnit_val]
  ext i j : 1
  rw [constantMatrix_apply]; fin_cases i <;> fin_cases j <;> simp

variable {X Y : Type} {Q : CoordinateRing X}

/-- Regular formal series. -/
def RegularSeries (Q : CoordinateRing X) (f : X → Series) : Prop :=
  ∀ n, IsPolynomial Q (fun x => _root_.PowerSeries.coeff n (f x))

def RegularMatrixSeries (Q : CoordinateRing X) (f : X → MatrixSeries) : Prop :=
  ∀ n, IsPolynomial Q (fun x => coeff n (f x))

namespace RegularSeries
variable {f g : X → Series}

theorem congr (h : RegularSeries Q f) (e : ∀ x, f x = g x) : RegularSeries Q g :=
  funext e ▸ h

theorem comp (h : RegularSeries Q f) {S : CoordinateRing Y} {u : Y → X} (hu : IsRegular S Q u) :
    RegularSeries S (fun y => f (u y)) :=
  fun n => (h n).comp hu

theorem const (s : Series) : RegularSeries Q (fun _ => s) :=
  fun _ => IsPolynomial.const _

theorem of_C {a : X → ℂ} (h : IsPolynomial Q a) : RegularSeries Q (fun x => C (a x)) := by
  intro n
  simp only [coeff_C]
  by_cases e : n = 0
  · simpa [e]
  · simpa [e] using (IsPolynomial.const (O := Q) (0 : ℂ))

theorem constantCoeff (h : RegularSeries Q f) :
    IsPolynomial Q (fun x => PowerSeries.constantCoeff (f x)) := by
  simpa only [coeff_zero_eq_constantCoeff] using h 0

theorem add (hf : RegularSeries Q f) (hg : RegularSeries Q g) :
    RegularSeries Q (fun x => f x + g x) :=
  fun n => by simpa only [map_add] using (hf n).add (hg n)

theorem neg (hf : RegularSeries Q f) : RegularSeries Q (fun x => - f x) :=
  fun n => by simpa only [map_neg] using (hf n).neg

theorem sub (hf : RegularSeries Q f) (hg : RegularSeries Q g) :
    RegularSeries Q (fun x => f x - g x) :=
  fun n => by simpa only [map_sub] using (hf n).sub (hg n)

theorem mul (hf : RegularSeries Q f) (hg : RegularSeries Q g) :
    RegularSeries Q (fun x => f x * g x) := by
  intro n
  simp only [_root_.PowerSeries.coeff_mul]
  exact IsPolynomial.sum fun _ _ => (hf _).mul (hg _)

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → Series} (h : ∀ i ∈ s, RegularSeries Q (f i)) :
    RegularSeries Q (fun x => ∑ i ∈ s, f i x) := by
  intro n
  simp only [map_sum]
  exact IsPolynomial.sum fun i hi => h i hi _

theorem scale (hf : RegularSeries Q f) {c : X → ℂ} (hc : IsPolynomial Q c) :
    RegularSeries Q (fun x => rescale (c x) (f x)) := by
  intro n
  simpa only [coeff_rescale] using (hc.pow n).mul (hf n)

end RegularSeries

/-- Solve convolution equation. -/
theorem poly_divide
    {B : Type} [Ring B] [Algebra ℂ B] {f g h : ℕ → X → B}
    (e : ∀ n x, h n x = ∑ p ∈ Finset.antidiagonal n, f p.1 x * g p.2 x)
    {v : X → B} (hv : IsPolynomial Q v) (hi : ∀ x, v x * f 0 x = 1)
    (hf : ∀ n, IsPolynomial Q (f n)) (hh : ∀ n, IsPolynomial Q (h n)) (n : ℕ) :
    IsPolynomial Q (g n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let s := (Finset.antidiagonal n).erase (0, n)
    have hlt (p) (hp : p ∈ s) : p.2 < n := by
      simp [s] at hp
      cases p
      simp at hp ⊢
      omega
    refine (hv.mul ((hh n).sub (IsPolynomial.sum (s := s) fun p hp =>
      (hf p.1).mul (ih _ (hlt p hp))))).congr ?_
    intro x
    dsimp [s]
    rw [e, Finset.sum_erase_eq_sub (by simp), sub_sub_cancel, ← mul_assoc, hi, one_mul]

theorem RegularSeries.inv {f : X → T} (h : RegularSeries Q (fun x => (f x).val))
    (hb : IsPolynomial Q (fun x => (torBase (f x)).inv)) :
    RegularSeries Q (fun x => (f x).inv) := by
  refine poly_divide ?_ hb ?_ h (RegularSeries.const (Q := Q) 1)
  · intro n x
    rw [← _root_.PowerSeries.coeff_mul, Units.val_inv]
  · intro x
    rw [coeff_zero_eq_constantCoeff]; exact (torBase (f x)).inv_val

namespace RegularMatrixSeries
variable {f g : X → MatrixSeries}

theorem congr (h : RegularMatrixSeries Q f) (e : ∀ x, f x = g x) : RegularMatrixSeries Q g :=
  funext e ▸ h

theorem comp (h : RegularMatrixSeries Q f) {S : CoordinateRing Y} {u : Y → X}
    (hu : IsRegular S Q u) :
    RegularMatrixSeries S (fun y => f (u y)) :=
  fun n => (h n).comp hu

theorem entry (h : RegularMatrixSeries Q f) (i j : Fin 2) :
    RegularSeries Q (fun x => f x i j) :=
  fun n => (h n).map (Matrix.entryLinearMap ℂ _ i j)

theorem mk (h : ∀ i j, RegularSeries Q (fun x => f x i j)) :
    RegularMatrixSeries Q f :=
  fun n => IsPolynomial.matrix fun i j => h i j n

theorem const (D : MatrixSeries) : RegularMatrixSeries Q (fun _ => D) :=
  fun _ => IsPolynomial.const _

theorem of_constantMatrix {a : X → M} (h : IsPolynomial Q a) :
    RegularMatrixSeries Q (fun x => constantMatrix (a x)) :=
  mk fun i j => RegularSeries.of_C (h.map (Matrix.entryLinearMap ℂ _ i j))

theorem to_constantCoeff (h : RegularMatrixSeries Q f) :
    IsPolynomial Q (fun x => constantCoeff (f x)) := by simpa using h 0

theorem add (hf : RegularMatrixSeries Q f) (hg : RegularMatrixSeries Q g) :
    RegularMatrixSeries Q (fun x => f x + g x) :=
  fun n => by simpa only [map_add] using (hf n).add (hg n)

theorem sub (hf : RegularMatrixSeries Q f) (hg : RegularMatrixSeries Q g) :
    RegularMatrixSeries Q (fun x => f x - g x) :=
  fun n => by simpa only [map_sub] using (hf n).sub (hg n)

theorem smul {s : X → Series} (hs : RegularSeries Q s) (hf : RegularMatrixSeries Q f) :
    RegularMatrixSeries Q (fun x => s x • f x) :=
  mk fun i j => hs.mul (hf.entry i j)

theorem mul (hf : RegularMatrixSeries Q f) (hg : RegularMatrixSeries Q g) :
    RegularMatrixSeries Q (fun x => f x * g x) := by
  intro n
  simp only [coeff_mul]
  exact IsPolynomial.sum fun _ _ => (hf _).mul (hg _)

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → MatrixSeries}
    (h : ∀ i ∈ s, RegularMatrixSeries Q (f i)) :
    RegularMatrixSeries Q (fun x => ∑ i ∈ s, f i x) := by
  intro n
  simp only [map_sum]
  exact IsPolynomial.sum fun i hi => h i hi _

theorem det (hf : RegularMatrixSeries Q f) : RegularSeries Q (fun x => (f x).det) := by
  simp only [Matrix.det_fin_two]
  exact ((hf.entry 0 0).mul (hf.entry 1 1)).sub ((hf.entry 0 1).mul (hf.entry 1 0))

theorem trace (hf : RegularMatrixSeries Q f) : RegularSeries Q (fun x => (f x).trace) :=
  RegularSeries.sum fun i _ => hf.entry i i

theorem inv {f : X → InvertibleSeries} (h : RegularMatrixSeries Q (fun x => (f x).val))
    (hb : IsPolynomial Q (fun x => (base (f x)).inv)) :
    RegularMatrixSeries Q (fun x => (f x).inv) := by
  refine poly_divide ?_ hb ?_ h (const (Q := Q) 1)
  · intro n x; rw [← coeff_mul, Units.val_inv]
  · intro x; rw [coeff_zero]; exact (base (f x)).inv_val

end RegularMatrixSeries

end

end OAI.RepresentationTheory.Graded.GL2Jet

/-! Formal jets with projective coordinates. -/

namespace OAI.RepresentationTheory.Graded.GL2Jet

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

open PowerSeries hiding X

variable {X : Type} {Q : CoordinateRing X}

/-- Coordinates generated by matrix coefficients of conjugation. -/
def proj : CoordinateRing InvertibleSeries :=
  Algebra.adjoin ℂ {f | ∃ n i j a b, f = fun p => coeff n (Ad p (matrixUnit i j)) a b}

theorem regular_Ad (i j : Fin 2) : RegularMatrixSeries proj (fun p => Ad p (matrixUnit i j)) :=
  fun n => IsPolynomial.matrix fun a b => IsPolynomial.scalar.mpr
    (Algebra.subset_adjoin ⟨n, i, j, a, b, rfl⟩)

theorem reg_proj {p : X → InvertibleSeries} :
    IsRegular Q proj p ↔ ∀ i j, RegularMatrixSeries Q (fun x => Ad (p x) (matrixUnit i j)) := by
  refine ⟨fun h i j => (regular_Ad i j).comp h, fun h => IsRegular.adjoin ?_⟩
  rintro _ ⟨n, i, j, a, b, rfl⟩
  exact IsPolynomial.scalar.mp (((h i j).entry a b) n)

theorem RegularMatrixSeries.ad {p : X → InvertibleSeries} {D : X → MatrixSeries}
    (hp : IsRegular Q proj p)
    (hD : RegularMatrixSeries Q D) : RegularMatrixSeries Q (fun x => Ad (p x) (D x)) :=
  (RegularMatrixSeries.sum (s := Finset.univ) fun i _ => RegularMatrixSeries.sum
      (s := Finset.univ) fun j _ =>
    RegularMatrixSeries.smul (hD.entry i j) (reg_proj.mp hp i j)).congr (fun _ => Ad_sum ..)

theorem reg_base : IsRegular proj (coord True) base := by
  refine reg_Ad.mpr fun i j => (regular_Ad i j).to_constantCoeff.congr fun p => ?_
  rw [constantCoeff_Ad, constantCoeff_e]

theorem reg_constantUnit : IsRegular (coord True) proj constantUnit := by
  refine reg_proj.mpr fun i j =>
    (RegularMatrixSeries.of_constantMatrix (poly_Ad (matrixUnit i j))).congr fun g => ?_
  rw [constantMatrix_Ad, constantMatrix_e]

theorem reg_full {p : X → InvertibleSeries} (h : RegularMatrixSeries Q (fun x => (p x).val))
    (hb : IsPolynomial Q (fun x => (base (p x)).inv)) : IsRegular Q proj p :=
  reg_proj.mpr fun i j =>
    (h.mul (RegularMatrixSeries.const (matrixUnit i j))).mul (h.inv hb)

theorem proj_regular : RegularGroup proj where
  reg_mul := reg_proj.mpr fun i j =>
    ((regular_Ad i j).comp IsRegular.snd |>.ad IsRegular.fst).congr fun _ => (Ad_mul ..).symm
  reg_inv := reg_proj.mpr fun i j =>
    RegularMatrixSeries.mk fun a b =>
      ((regular_Ad b a).entry j i).congr fun _ => (Ad_inv_e ..).symm

theorem eq_of_Ad {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : InvertibleSeries → V} (hf : IsPolynomial proj f) {p q : InvertibleSeries}
    (h : ∀ i j, Ad p (matrixUnit i j) = Ad q (matrixUnit i j)) : f p = f q := by
  apply dual_ext
  intro l
  have hl := IsPolynomial.scalar.mp (hf.map l)
  suffices ∀ s ∈ proj, s p = s q from this _ hl
  intro s hs
  induction hs using Algebra.adjoin_induction with
  | mem s hs =>
    obtain ⟨n, i, j, a, b, rfl⟩ := hs
    simp only [h]
  | algebraMap _ => rfl
  | add _ _ _ _ ih ih' => exact congrArg₂ (· + ·) ih ih'
  | mul _ _ _ _ ih ih' => exact congrArg₂ (· * ·) ih ih'

/-- Torus jet coordinates. -/
def tor : CoordinateRing T :=
  Algebra.adjoin ℂ ((Set.range fun n => fun t => _root_.PowerSeries.coeff n t.val) ∪
    (Set.range fun n => fun t => _root_.PowerSeries.coeff n t.inv))

theorem tor_val : RegularSeries tor (fun t => t.val) :=
  fun n => IsPolynomial.scalar.mpr (Algebra.subset_adjoin (Or.inl ⟨n, rfl⟩))

theorem tor_inv : RegularSeries tor (fun t => t.inv) :=
  fun n => IsPolynomial.scalar.mpr (Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩))

theorem reg_tor {t : X → T} :
    IsRegular Q tor t ↔ RegularSeries Q (fun x => (t x).val) ∧ RegularSeries Q
      (fun x => (t x).inv) := by
  refine ⟨fun h => ⟨tor_val.comp h, tor_inv.comp h⟩,
    fun ⟨h, h'⟩ => IsRegular.adjoin ?_⟩
  rintro _ (⟨n,rfl⟩|⟨n,rfl⟩)
  · exact IsPolynomial.scalar.mp (h n)
  · exact IsPolynomial.scalar.mp (h' n)

theorem tor_regular : RegularGroup tor where
  reg_mul := reg_tor.mpr
    ⟨(tor_val.comp IsRegular.fst).mul (tor_val.comp IsRegular.snd),
     (tor_inv.comp IsRegular.snd).mul (tor_inv.comp IsRegular.fst)⟩
  reg_inv := reg_tor.mpr ⟨tor_inv, tor_val⟩

theorem reg_torBase : IsRegular tor puncturedLine torBase :=
  reg_puncturedLine.mpr ⟨tor_val.constantCoeff, tor_inv.constantCoeff⟩

theorem reg_torConstantUnit : IsRegular puncturedLine tor torConstantUnit :=
  reg_tor.mpr ⟨RegularSeries.of_C puncturedLine_val, RegularSeries.of_C puncturedLine_inv⟩

theorem reg_pinch : IsRegular tor proj diagFirst := by
  apply reg_proj.mpr
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Ad_diagFirst₀, Ad_diagFirst₁, Ad_diagFirst₂]
  exact ⟨⟨RegularMatrixSeries.const _, RegularMatrixSeries.smul tor_val
        (RegularMatrixSeries.const _)⟩,
         ⟨RegularMatrixSeries.smul tor_inv (RegularMatrixSeries.const _), RegularMatrixSeries.const _⟩⟩

/-- Loop rescaling. -/
def dilate (c : ℂ) : InvertibleSeries →* InvertibleSeries :=
  Units.map (rescale c).mapMatrix.toMonoidHom

theorem dilate_val (c : ℂ) (p : InvertibleSeries) (i j : Fin 2) :
    (dilate c p).val i j = rescale c (p.val i j) := rfl

@[simp] theorem dilate_zero (p : InvertibleSeries) : dilate 0 p = constantUnit (base p) := by
  apply Units.ext
  ext i j : 1
  exact rescale_zero_apply _

@[simp] theorem dilate_one (p : InvertibleSeries) : dilate 1 p = p := by
  apply Units.ext
  ext i j : 1
  rw [dilate_val, rescale_one]
  rfl

theorem dilate_mul (a b : ℂ) (p : InvertibleSeries) : dilate (a*b) p = dilate a (dilate b p) := by
  apply Units.ext
  ext i j : 1
  rw [dilate_val, dilate_val, dilate_val, rescale_rescale, mul_comm]

theorem dilate_Ad (c : ℂ) (p : InvertibleSeries) (i j a b : Fin 2) :
    Ad (dilate c p) (matrixUnit i j) a b = rescale c (Ad p (matrixUnit i j) a b) := by
  rw [Ad_e, Ad_e, map_mul]
  rfl

theorem coeff_dilate_Ad (n : ℕ) (c : ℂ) (p : InvertibleSeries) (i j : Fin 2) :
    coeff n (Ad (dilate c p) (matrixUnit i j)) = c^n • coeff n (Ad p (matrixUnit i j)) := by
  ext
  rw [coeff_apply, dilate_Ad, coeff_rescale]
  rfl

theorem reg_dilate :
    IsRegular (line.prod proj) proj (fun x => dilate x.1 x.2) := by
  refine reg_proj.mpr fun i j => RegularMatrixSeries.mk fun a b => ?_
  simp only [dilate_Ad]
  exact (((regular_Ad i j).entry a b).comp IsRegular.snd).scale (line_var.comp IsRegular.fst)

def torDilate (c : ℂ) : T →* T :=
  Units.map (rescale c).toMonoidHom

theorem torDilate_val (c : ℂ) (t : T) :
    (torDilate c t).val = rescale c t.val := rfl

@[simp] theorem torDilate_zero (t : T) :
    torDilate 0 t = torConstantUnit (torBase t) :=
  Units.ext (rescale_zero_apply _)

@[simp] theorem torDilate_one (t : T) : torDilate 1 t = t := by
  apply Units.ext
  rw [torDilate_val, rescale_one]
  rfl

theorem torDilate_mul (a b : ℂ) (t : T) :
    torDilate (a*b) t = torDilate a (torDilate b t) := by
  apply Units.ext
  rw [torDilate_val, torDilate_val, torDilate_val, rescale_rescale, mul_comm]

theorem reg_torDilate :
    IsRegular (line.prod tor) tor (fun x => torDilate x.1 x.2) :=
  reg_tor.mpr
    ⟨(tor_val.comp IsRegular.snd).scale (line_var.comp IsRegular.fst),
     (tor_inv.comp IsRegular.snd).scale (line_var.comp IsRegular.fst)⟩

theorem dilate_pinch (c : ℂ) (t : T) :
    dilate c (diagFirst t) = diagFirst (torDilate c t) := by
  apply Units.ext
  ext i j : 1
  rw [dilate_val, diagFirst_val, diagFirst_val, torDilate_val]
  fin_cases i <;> fin_cases j <;> simp

end

end OAI.RepresentationTheory.Graded.GL2Jet
