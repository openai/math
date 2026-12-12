module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic
public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

/-!
# Underlying complex

Bridge between weakly graded total rings and cochain complexes.

* `A.cx` has terms the actual pieces. Elements coerce to the total ring
  (`simp` lemmas here and on `GA.Piece`).
* `φ.cx` is the induced cochain map.
* `A.cup` is multiplication, with `cup_DGA`, `cup_flip`, `φ.cup`.
* `A.scalar f` for `f : R →+* A.constants` is an action through
  multiplication (so mind the ℤ case; see docstring).
* `A.singleMap` induces a cochain map from a ring in degree zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CDGA

/-- Complex on the actual designated pieces. -/
@[implicit_reducible] def cx (A : CDGA) : Cx where
  E i := .of (A.Piece i)
  d := A.diff
  d_d := A.diff_diff

variable {A B C : CDGA} {i j k : ℤ}

instance : CoeOut (A.cx.E i) A := ⟨GA.Piece.val⟩

instance : CommRing (A.cx.E 0) := (inferInstance : CommRing A.deg0)

instance : Module A.deg0 (A.cx.E i) := (inferInstance : Module A.deg0 (A.Piece i))

@[ext] lemma e_ext {x y : A.cx.E i} (h : (x : A) = y) : x = y := GA.Piece.ext h

-- These coercion lemmas accompany those for Piece itself, to match
-- discrimination keys when the type is syntactically a Cx term.
@[simp] lemma cx_val_zero : ((0 : A.cx.E i) : A) = 0 := rfl

@[simp] lemma cx_val_add (x y : A.cx.E i) :
    (↑(x + y) : A) = (x : A) + y := rfl

@[simp] lemma cx_val_sub (x y : A.cx.E i) :
    (↑(x - y) : A) = (x : A) - y := rfl

@[simp] lemma cx_val_neg (x : A.cx.E i) : (↑(-x) : A) = -(x : A) := rfl

@[simp] lemma cx_val_one : ((1 : A.cx.E 0) : A) = 1 := rfl

@[simp] lemma cx_val_mul (x y : A.cx.E 0) :
    (↑(x * y) : A) = (x : A) * y := rfl

@[simp] lemma cx_val_nsmul (n : ℕ) (x : A.cx.E i) :
    (↑(n • x) : A) = n • (x : A) := rfl

@[simp] lemma cx_val_zsmul (n : ℤ) (x : A.cx.E i) :
    (↑(n • x) : A) = n • (x : A) := rfl

@[simp] lemma cx_val_sum {ι} (s : Finset ι) (f : ι → A.cx.E i) :
    (↑(∑ k ∈ s, f k) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

@[simp] lemma cx_val_smul (r : A.deg0) (x : A.cx.E i) :
    (↑(r • x) : A) = r • (x : A) := rfl

lemma cx_d (A : CDGA) (h : i + 1 = j) : A.cx.d h = A.diff h := rfl

@[simp] lemma cx_val_d (h : i + 1 = j) (x : A.cx.E i) :
    (A.cx.d h x : A) = A.d x := rfl

lemma cycle_iff (x : A.cx.E i) : A.cx.Cycle x ↔ A.d x = 0 :=
  (@GA.Piece.val_eq_zero _ _ (A.cx.d rfl x)).symm

lemma bdry_iff (x : A.cx.E i) :
    A.cx.Bdry x ↔ ∃ y ∈ A.deg (i - 1), A.d y = x := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨_, y.property, rfl⟩
  · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, e_ext h⟩

namespace Hom

/-- Induced map on complexes. -/
def cx (φ : A.Hom B) : A.cx ⟶ₖ B.cx where
  f := φ.component
  comm h x := (φ.map_diff h x).symm

lemma cx_f (φ : A.Hom B) (i : ℤ) : φ.cx.f i = φ.component i := rfl

@[simp] lemma cx_val_f (φ : A.Hom B) (x : A.cx.E i) :
    (φ.cx.f i x : B) = φ.f x := rfl

@[simp] lemma cx_one (φ : A.Hom B) : φ.cx.f 0 1 = 1 := e_ext (map_one φ.f)

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (ψ : B.Hom C) (φ : A.Hom B) :
    (ψ.comp φ).cx = ψ.cx.comp φ.cx := rfl

lemma qiso_of_bijective (φ : A.Hom B) (h : φ.Bijective) : φ.cx.Qiso :=
  φ.cx.qiso_of_bijective h.component_bijective

end Hom

/-! ## Cup -/

end OAI.NumberTheory.Transcendence.CDGA

namespace OAI.NumberTheory.Transcendence.GA

variable (A : GA) {i j : ℤ} {x y : A}

lemma cxSign (i : ℤ) : Cx.sign i = if Odd i then -1 else 1 := by
  split
  · rw [Cx.sign_eq_of_even (j := 1), Cx.sign_one]
    exact (show Odd i from ‹_›).sub_odd odd_one
  · rw [Cx.sign_eq_of_even (j := 0), Cx.sign_zero]
    rw [sub_zero]
    exact Int.not_odd_iff_even.mp ‹_›

lemma sign_eq (hx : x ∈ A.deg i) : A.sign x = Cx.sign i • x := by
  rw [A.sign_piece hx, cxSign]
  split <;> simp

lemma mul_swap (hx : x ∈ A.deg i) (hy : y ∈ A.deg j) :
    x * y = Cx.sign (i*j) • (y * x) := by
  rw [A.comm_piece hx hy, cxSign]
  split <;> simp

end OAI.NumberTheory.Transcendence.GA

namespace OAI.NumberTheory.Transcendence.CDGA

variable {A B : CDGA} {i j k : ℤ}

lemma d_mul_degree {x : A} (hx : x ∈ A.deg i) (y : A) :
    A.d (x * y) = A.d x * y + Cx.sign i • (x * A.d y) := by
  rw [A.d_mul, A.sign_eq hx, smul_mul_assoc]

/-- Cup pairing from multiplication. -/
def cup (A : CDGA) : Cx.Pairing A.cx A.cx A.cx where
  f h := Cx.biAdd (fun x y => ⟨_, A.mul_mem_of_add_eq h x.property y.property⟩)
    (fun x x' y => e_ext (add_mul x.val x'.val y.val))
    (fun x y y' => e_ext (mul_add x.val y.val y'.val))
  leibniz _ _ _ _ x y := e_ext (d_mul_degree x.property y)

@[simp] lemma coe_cup (h : i + j = k) (x : A.cx.E i) (y : A.cx.E j) :
    (A.cup.f h x y : A) = (x : A) * y := rfl

@[simp] lemma cycle_one (A : CDGA) : A.cx.Cycle (1 : A.cx.E 0) :=
  (cycle_iff _).mpr A.d_one

lemma cup_DGA (A : CDGA) : A.cup.DGA 1 where
  assoc := by
    intro _ _ _ _ _ _ _ _ _ x y z
    exact e_ext (mul_assoc x.val y.val z.val)
  cycle_one := A.cycle_one
  one_mul x := e_ext (one_mul x.val)
  mul_one x := e_ext (mul_one x.val)

lemma cup_flip (A : CDGA) : A.cup.flip = A.cup := by
  apply Cx.Pairing.ext
  intro i j k h x y
  exact e_ext (A.mul_swap x.property y.property).symm

lemma cup_sq (hi : Odd i) (h : i + i = k) (x : A.cx.E i) : A.cup.f h x x = 0 :=
  e_ext (A.mul_self_odd hi x.property)

lemma Hom.cup (φ : A.Hom B) : A.cup.Maps B.cup φ.cx φ.cx φ.cx := by
  intro _ _ _ _ x y
  exact e_ext (map_mul φ.f x.val y.val)

/-! ## Scalars -/

variable {R S : Type*} [Ring R] [Ring S]

instance : A.cx.Scalar A.constants where
  d_smul _ r x := e_ext (A.d_smul_const r x.val)

@[simp] lemma cx_val_const_smul (r : A.constants) (x : A.cx.E i) :
    (↑(r • x) : A) = r • (x : A) := rfl

/-- Action through the constants. On terms this is the multiplication
action, so not necessarily definally compatible with the canonical
action when R=ℤ! (Propositionally equal by subsingleton.) If using a
different action, see `eq_scalar` for comparing. -/
@[implicit_reducible] def scalar (A : CDGA) (f : R →+* A.constants) : A.cx.Scalar R :=
  A.cx.compHom f

lemma scalar_smul (f : R →+* A.constants) (r : R) (x : A.cx.E i) :
    letI := A.scalar f
    r • x = f r • x := rfl

lemma scalar_val_smul (f : R →+* A.constants) (r : R) (x : A.cx.E i) :
    letI := A.scalar f
    (↑(r • x) : A) = (↑(f r : A.deg0) : A) * x := rfl

lemma cup_bilinear_const (A : CDGA) : A.cup.Bilinear A.constants where
  left := by
    intro _ _ _ _ r x y
    exact e_ext (smul_mul_assoc (r : A.deg0) x.val y.val)
  right := by
    intro _ _ _ _ r x y
    exact e_ext (mul_smul_comm (r : A.deg0) x.val y.val)

lemma cup_bilinear (A : CDGA) (f : R →+* A.constants) :
    letI := A.scalar f
    A.cup.Bilinear R :=
  letI := A.scalar f
  ⟨by intro _ _ _ h r; exact A.cup_bilinear_const.left h (f r),
   by intro _ _ _ h r; exact A.cup_bilinear_const.right h (f r)⟩

lemma Hom.semilinear_const (φ : A.Hom B) : φ.cx.Semilinear φ.constants :=
  fun i r x => φ.component_smul i (r : A.deg0) x

lemma Hom.semilinear (φ : A.Hom B) {f : R →+* A.constants} {g : S →+* B.constants}
    (σ : R →+* S) (h : ∀ r, φ.constants (f r) = g (σ r)) :
    letI := A.scalar f
    letI := B.scalar g
    φ.cx.Semilinear σ := by
  intro i r x
  show φ.cx.f i (f r • x) = g (σ r) • _
  rw [φ.semilinear_const, h]

lemma Hom.linear (φ : A.Hom B) {f : R →+* A.constants} {g : R →+* B.constants}
    (h : ∀ r, φ.constants (f r) = g r) :
    letI := A.scalar f
    letI := B.scalar g
    φ.cx.Linear R :=
  φ.semilinear (.id R) h

lemma eq_scalar [s : A.cx.Scalar R] (f : R →+* A.constants)
    (h : ∀ (i : ℤ) (r : R) (x : A.cx.E i), r • x = f r • x) :
    s = A.scalar f :=
  Cx.Scalar.ext (funext fun i => Module.ext' _ _ (h i))


/-! ## Bounds and concentration -/

lemma subsingleton_E_iff : Subsingleton (A.cx.E i) ↔ A.deg i = ⊥ := by
  constructor
  · intro h
    exact bot_unique (fun x hx =>
      congrArg GA.Piece.val (h.elim ⟨x, hx⟩ 0))
  · intro h
    have z (x : A.cx.E i) : (x : A) = 0 := (show (x : A) ∈ (⊥ : AddSubgroup A) by
      rw [← h]; exact x.property)
    exact ⟨fun x y => e_ext ((z x).trans (z y).symm)⟩

lemma isGE_zero_iff : A.cx.IsGE 0 ↔ A.Nonneg :=
  forall_congr' (fun _ => forall_congr' (fun _ => subsingleton_E_iff))

lemma isGE_zero (A : CDGA) (h : A.Nonneg) : A.cx.IsGE 0 := isGE_zero_iff.mpr h

namespace only

variable (K : Type*) [CommRing K]

@[simp] lemma d (h : i + 1 = j) : (only K).cx.d h = 0 := rfl

/-- Identification of the complex of a ring concentrated in degree zero. -/
def toSingle : (only K).cx ⟶ₖ Cx.single 0 K where
  f i := {
    toFun := fun x => Cx.single.mk' x.val fun hi =>
      ((GA.mem_only_deg K x.val i).mp x.property).resolve_left hi
    map_zero' := rfl
    map_add' _ _ := rfl }
  comm _ _ := rfl

def ofSingle : Cx.single 0 K ⟶ₖ (only K).cx where
  f i := (only K).toPiece i Cx.single.val fun x =>
    (GA.mem_only_deg K _ i).mpr (or_iff_not_imp_left.mpr fun hi =>
      Cx.single.val_zero_of_ne x hi)
  comm _ _ := rfl

@[simp] lemma toSingle_f (x : (only K).cx.E i) :
    Cx.single.val ((toSingle K).f i x) = x.val := rfl

@[simp] lemma ofSingle_f (x : (Cx.single 0 K).E i) :
    ((ofSingle K).f i x).val = Cx.single.val x := rfl

@[simp] lemma toSingle_comp : (toSingle K).comp (ofSingle K) = .id _ := rfl

@[simp] lemma ofSingle_comp : (ofSingle K).comp (toSingle K) = .id _ := rfl

lemma toSingle_cup :
    (only K).cup.Maps (Cx.single.mul K) (toSingle K) (toSingle K) (toSingle K) := by
  intro _ _ _ _ _ _
  rfl

lemma ofSingle_cup :
    (Cx.single.mul K).Maps (only K).cup (ofSingle K) (ofSingle K) (ofSingle K) := by
  intro _ _ _ _ _ _
  rfl

end only

variable {K : Type*} [CommRing K]

def singleMap (A : CDGA) (f : K →+* A.constants) : Cx.single 0 K ⟶ₖ A.cx :=
  (onlyLift f).cx.comp (only.ofSingle K)

@[simp] lemma singleMap_f (f : K →+* A.constants) (x : (Cx.single 0 K).E i) :
    ((A.singleMap f).f i x : A) = (f (Cx.single.val x) : A.deg0) := rfl

lemma singleMap_cup (f : K →+* A.constants) :
    (Cx.single.mul K).Maps A.cup (A.singleMap f) (A.singleMap f) (A.singleMap f) :=
  (onlyLift f).cup.comp (only.ofSingle_cup K)

lemma singleMap_naturality {L : Type*} [CommRing L]
    (φ : A.Hom B) (σ : K →+* L) {f : K →+* A.constants} {g : L →+* B.constants}
    (h : ∀ r, φ.constants (f r) = g (σ r)) :
    φ.cx.comp (A.singleMap f) =
      (B.singleMap g).comp (Cx.single.map 0 σ.toAddMonoidHom) :=
  Cx.Hom.ext fun _ x => e_ext
    (congrArg (fun c : B.constants => ((c : B.deg0) : B)) (h (Cx.single.val x)))

lemma singleMap_linear [Module R K]
    (f : K →+* A.constants) {g : R →+* A.constants}
    (h : ∀ (r : R) (x : K), f (r • x) = g r * f x) :
    letI := A.scalar g
    (A.singleMap f).Linear R :=
  fun _ r x => e_ext
    (congrArg (fun c : A.constants => ((c : A.deg0) : A)) (h r (Cx.single.val x)))

lemma singleMap_linear_base (f : K →+* A.constants) :
    letI := A.scalar f
    (A.singleMap f).Linear K :=
  singleMap_linear f (map_mul f)

end OAI.NumberTheory.Transcendence.CDGA
