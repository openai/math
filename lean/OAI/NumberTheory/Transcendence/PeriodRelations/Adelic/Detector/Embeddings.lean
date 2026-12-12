module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Target
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# The flag across embeddings

Given a Betti flag at one embedding, stable under gauges,
and aligned with de Rham flag by the period matrix:
at other embeddings we can arrange this too, even using an
integral basis (change of basis in GL over ℤ). Also maps out
of the T-block, interwined with gauges, descend across embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open Cell Groups

variable {K : Type} [Field K] {s t u : K →+* ℂ}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
open MumfordTate.M

variable {U F T : Type} [DecidableEq U] [Fintype U]
  [DecidableEq F] [Fintype F] [DecidableEq T] [Fintype T]

-- cf. Groups.MatrixModels.Test and MixedTate.MT.Folio
open Cardinal in
lemma conjugate [Countable K] (s t : K →+* ℂ) : ∃ σ : GalC, ∀ x, σ (s x) = t x := by
  have := s.charZero
  have h1 : Algebra.trdeg ℚ K ≤ ℵ₀ := by
    obtain ⟨_,h⟩ := exists_isTranscendenceBasis ℚ K
    rw [← h.cardinalMk_eq_trdeg]
    exact mk_le_aleph0
  have h2 : ℵ₀ < Algebra.trdeg ℚ ℂ := by
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    obtain ⟨_,h⟩ := exists_isTranscendenceBasis ℚ ℂ
    rw [← h.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h
        (by simp) aleph0_lt_mk]
    exact aleph0_lt_mk
  let e := s.toRatAlgHom.equivFieldRange
  obtain ⟨σ,h⟩ := Fields.exists_extend (t.toRatAlgHom.comp e.symm.toAlgHom)
    (.inr (e.trdeg_eq.symm.trans_lt (h1.trans_lt h2)))
  exact ⟨σ.toRingEquiv,fun x => (h (e x)).trans (congrArg t (e.symm_apply_apply x))⟩

local notation "I" => U ⊕ F ⊕ T

/-- Move from the target map A on T, to B, along a coordinate
transformation on flag space and target. -/
structure LinesUp (M : GL I ℂ) (P : GL m ℂ) (A B : Matrix m T ℂ) : Prop where
  flag : IsFlag M.val
  comm : B * tblock M.val = P.val * A

namespace LinesUp

variable {M N : GL (U ⊕ F ⊕ T) ℂ} {P Q : GL m ℂ} {A B C : Matrix m T ℂ}

lemma trans (h : LinesUp M P A B) (k : LinesUp N Q B C) :
    LinesUp (N*M) (Q*P) A C :=
  ⟨k.flag.gl_mul h.flag, by
    rw [Units.val_mul,k.flag.tblock_mul h.flag]
    exact Floats.trans (P := h.flag.tgl) (P' := k.flag.tgl) h.comm k.comm⟩

lemma symm (h : LinesUp M P A B) : LinesUp M⁻¹ P⁻¹ B A :=
  ⟨h.flag.gl_inv,Floats.symm (P := h.flag.tgl) h.comm⟩

lemma unique (h : LinesUp M P A B) (k : LinesUp M P A C) : B = C :=
  by
    rw [← Matrix.mul_one B,← Matrix.mul_one C,← Units.mul_inv h.flag.tgl,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.flag.tgl_val,h.comm,k.comm]

lemma gal (h : LinesUp M P A B) (σ : GalC) :
    LinesUp (glGal σ M) (glGal σ P) (A.map σ.toRingHom) (B.map σ.toRingHom) :=
  ⟨h.flag.gl_map _, Floats.map (P := h.flag.tgl) h.comm _⟩

lemma exists_end (f : IsFlag M.val) (P : GL m ℂ) (A : Matrix m T ℂ) :
    ∃ B, LinesUp M P A B := by
  refine ⟨P.val * A * f.tgl⁻¹.val,f,?_⟩
  rw [Matrix.mul_assoc,← f.tgl_val,Units.inv_mul,Matrix.mul_one]

lemma surj (h : LinesUp M P A B) (ha : Function.Surjective A.mulVec) :
    Function.Surjective B.mulVec := by
  intro y
  obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr P.isUnit y
  obtain ⟨x,rfl⟩ := ha v
  exact ⟨tblock M.val *ᵥ x, by rw [mulVec_mulVec,h.comm,mulVec_mulVec]⟩

end LinesUp

local notation "ι" => algebraMap ℚ ℂ

omit [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n] in
lemma mat_map_rat (A : Matrix m n ℚ) (σ : GalC) :
    (A.map ι).map σ.toRingHom = A.map ι := by ext; simp

section
variable [Geo.Comparison]

/-- The x-frame is a waypoint frame: gauges are flag-compatible, and
the rational Betti map to target intertwines them. -/
structure Alignment {C : Cell (SchFT K)} {i : ℤ}
    (x : C.Frames s i I) (X : Roped K m) (A : Matrix m T ℚ) : Prop where
  flag : IsFlag x.period.val
  action (g : Gauge s) : LinesUp (g.gl _ _ x.b) ((X.sys s).T g) (A.map ι) (A.map ι)
  surj : Function.Surjective A.mulVec

namespace Alignment

variable {C : Cell (SchFT K)} {i : ℤ}
variable {x : C.Frames s i (U ⊕ F ⊕ T)}
variable {X : Roped K m} {A : Matrix m T ℚ} (h : Alignment x X A)

include h

lemma along (r : Rope s s) : LinesUp (r.mat x.b x.b) (X.on r) (A.map ι) (A.map ι) := by
  rw [X.self,← r.gl_gauge]
  exact h.action _

lemma related (y : C.BBasis t i I) (r q : Rope s t) :
    LinesUp ((q.mat x.b y)⁻¹ * r.mat x.b y) ((X.on q)⁻¹ * X.on r)
      (A.map ι) (A.map ι) := by
  have := h.along (r.trans q.symm)
  rw [Rope.trans_mat _ _ _ y, X.trans,X.symm] at this
  exact this

/-- Compatibility with one rope implies compatibility with all. -/
lemma all (y : C.BBasis t i I) {q : Rope s t} {B : Matrix m T ℂ}
    (hq : LinesUp (q.mat x.b y) (X.on q) (A.map ι) B) (r : Rope s t) :
    LinesUp (r.mat x.b y) (X.on r) (A.map ι) B := by
  have k := (h.related y r q).trans hq
  rwa [mul_inv_cancel_left,mul_inv_cancel_left] at k

lemma exists_J : ∃ J : Matrix m T K, LinesUp x.period (X.per s) (A.map ι) (J.map s) := by
  obtain ⟨B,hB⟩ := LinesUp.exists_end h.flag (X.per s) (A.map ι)
  have fixed (σ : ℂ ≃+* ℂ) (hh : ∀ a, σ (s a) = s a) : B.map σ.toRingHom = B := by
    have e := h.along (Rope.jump σ hh)
    rw [Rope.jump_mat σ hh x x rfl,X.jump] at e
    have k := e.trans hB
    rw [mul_inv_cancel_left,mul_inv_cancel_left] at k
    have z := hB.gal σ
    rw [mat_map_rat] at z
    exact z.unique k
  obtain ⟨J,rfl⟩ := fixed_mat s B fixed
  exact ⟨J,hB⟩

variable [Countable K]

lemma arrange (y : C.Frames t i I) (hd : x.d = y.d) :
    ∃ G : GL I ℤ, IsFlag (y.period * glZ G).val := by
  obtain ⟨σ,hσ⟩ := conjugate s t
  let r := Rope.jump σ hσ
  obtain ⟨G,hG⟩ := arrange_flag (r.mat x.b y.b) (fun τ =>
    (h.related y.b (r.gal τ) r).flag)
  refine ⟨G⁻¹,?_⟩
  unfold r at hG
  rw [Rope.jump_mat _ _ _ _ hd] at hG
  have e := (h.flag.gl_map σ.toRingHom).gl_mul hG.gl_inv
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,_root_.mul_assoc,mul_inv_cancel_left] at e
  rwa [map_inv]

lemma read (y : C.Frames t i I) (hd : x.d = y.d) (hf : IsFlag y.period.val)
    {J : Matrix m T K} (hJ : LinesUp x.period (X.per s) (A.map ι) (J.map s)) :
    ∃ B : Matrix m T ℚ, Function.Surjective B.mulVec ∧
      LinesUp y.period (X.per t) (B.map ι) (J.map t) ∧
      ∀ r : Rope s t, LinesUp (r.mat x.b y.b) (X.on r) (A.map ι) (B.map ι) := by
  obtain ⟨σ,hσ⟩ := conjugate s t
  obtain ⟨B,hB⟩ := LinesUp.exists_end hf.gl_inv (X.per t)⁻¹ (J.map t)
  have ww (r : Rope s t) : LinesUp (r.mat x.b y.b) (X.on r) (A.map ι) B := by
    apply h.all y.b (q := Rope.jump σ hσ) _ r

    rw [Rope.jump_mat σ hσ x y hd,X.jump]
    have g := hJ.gal σ
    rw [mat_map_rat, show (J.map s).map σ.toRingHom = J.map t from Matrix.ext fun _ _ => hσ _] at g
    exact g.trans hB
  let q := Rope.jump σ hσ
  have fixed (τ : GalC) : B.map τ.toRingHom = B := by
    have g := (ww q).gal τ
    rw [mat_map_rat,← X.gal] at g
    exact g.unique (ww (q.gal τ))
  obtain ⟨B,rfl⟩ := fixed_mat ι B (fun τ _ => fixed τ)
  have hb := hB.symm
  rw [inv_inv,inv_inv] at hb
  exact ⟨B,(surjective_mulVec_map_iff ..).mp
    ((ww q).surj ((surjective_mulVec_map_iff ..).mpr h.surj)),
    hb,ww⟩

lemma to_flag (y : C.Frames t i I) (hd : x.d = y.d) (hf : IsFlag y.period.val)
    (r : Rope s t) : IsFlag (r.mat x.b y.b).val :=
  ((h.read y hd hf h.exists_J.choose_spec).choose_spec.2.2 r).flag

lemma any_flag (y : C.Frames t i I) (z : C.Frames u i I)
    (hd : x.d = y.d) (hf : IsFlag y.period.val)
    (hd' : x.d = z.d) (hf' : IsFlag z.period.val)
    (r : Rope t u) : IsFlag (r.mat y.b z.b).val := by
  obtain ⟨σ,hσ⟩ := conjugate s t
  let q := Rope.jump σ hσ
  have e := (h.to_flag z hd' hf' (q.trans r)).gl_mul (h.to_flag y hd hf q).gl_inv
  rwa [Rope.trans_mat _ _ _ y.b,mul_inv_cancel_right] at e

end Alignment
end

/-! ## Changing integral bases -/

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
lemma lattice_le {A : Matrix m n ℤ} {x : Basis m ℚ V} {y : Basis n ℚ V}
    (h : x.toMatrix y = A.map (algebraMap ℤ ℚ)) :
    Submodule.span ℤ (Set.range y) ≤ Submodule.span ℤ (Set.range x) := by
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  rw [← x.sum_repr (y j)]
  apply Submodule.sum_mem
  intro i _
  rw [show x.repr (y j) i = _ from congrArg (fun M => M i j) h, Matrix.map_apply,
    IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

lemma rotate_lattice (x : Basis m ℚ V) {A : Matrix m n ℤ} {B : Matrix n m ℤ}
    (h : A * B = 1) (h' : B * A = 1) :
    ∃ y : Basis n ℚ V,
      x.toMatrix y = A.map (algebraMap ℤ ℚ) ∧ y.toMatrix x = B.map (algebraMap ℤ ℚ) ∧
      Submodule.span ℤ (Set.range y) = Submodule.span ℤ (Set.range x) := by
  let a := Pi.basisFun ℚ n
  let f := algebraMap ℤ ℚ
  let g : (n → ℚ) ≃ₗ[ℚ] V := LinearEquiv.ofLinearMap (toLin a x (A.map f)) (toLin x a (B.map f))

    (by rw [← Matrix.toLin_mul,← Matrix.map_mul,h]; simp)
    (by rw [← Matrix.toLin_mul,← Matrix.map_mul,h']; simp)
  let y := a.map g
  have e : x.toMatrix y = A.map f := by
    calc
      _ = LinearMap.toMatrix a x g.toLinearMap := by
        ext i j
        rw [LinearMap.toMatrix_apply,Basis.toMatrix_apply]
        change _ = x.repr (g (a j)) i
        rw [show y = a.map g from rfl,Basis.map_apply]
      _ = _ := LinearMap.toMatrix_toLin ..
  have e' : y.toMatrix x = B.map f := by
    rw [← Matrix.mul_one (y.toMatrix x),← Matrix.map_one f (map_zero f) (map_one f),
      ← h,Matrix.map_mul, ← e,← Matrix.mul_assoc,Basis.toMatrix_mul_toMatrix,
      Basis.toMatrix_self,Matrix.one_mul]
  exact ⟨y,e,e',(lattice_le e).antisymm (lattice_le e')⟩

lemma rotate_integral {W : Type*} [AddCommGroup W]
    {f : W →ₗ[ℤ] V} {x : Basis m ℚ V}
    (hx : OAI.NumberTheory.Transcendence.IntegralBasis f x)
    {A : Matrix m n ℤ} {B : Matrix n m ℤ}
    (h : A * B = 1) (h' : B * A = 1) :
    ∃ y : Basis n ℚ V,
      x.toMatrix y = A.map (algebraMap ℤ ℚ) ∧ y.toMatrix x = B.map (algebraMap ℤ ℚ) ∧
      OAI.NumberTheory.Transcendence.IntegralBasis f y :=
  (rotate_lattice x h h').imp fun _ e => ⟨e.1,e.2.1,e.2.2.trans hx⟩

lemma rotate_period [Geo.Comparison] {C : Cell (SchFT K)} {i : ℤ}
    (x : C.Frames s i m) (hx : C.IntegralBasis (Sp.pt s) i x.b)
    (G : GL m ℤ) :
    ∃ y : C.Frames s i m, C.IntegralBasis (Sp.pt s) i y.b ∧ y.d = x.d ∧
      y.period = x.period * glZ G := by
  obtain ⟨b,h,-,hb⟩ := rotate_integral hx (Units.mul_inv G) (Units.inv_mul G)
  let y : C.Frames s i m := ⟨b,x.d⟩
  refine ⟨y,hb,rfl,Units.ext ?_⟩
  have e := Frames.period_change y x
  rw [show y.d = x.d from rfl,Basis.toMatrix_self,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul,show y.b = b from rfl,h] at e
  rw [Units.val_mul,e]
  congr 1

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
