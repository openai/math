module

public import OAI.NumberTheory.Transcendence.Groups.Affine.CartierIdeal
public import OAI.NumberTheory.Transcendence.Groups.Affine.CartierTestMatrix
public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# Representation equations

Stabilizer/transporter ideals for vector or intertwiner equations are heap ideals,
so radical by Cartier's theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set
open scoped TensorProduct

open TestPoint

variable {X : Type} [Preaffine X]
variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section

variable {ρ : X → GL n ℂ}

/-- Equations that `ρ` carries `v` to `w`. -/
def equationCoeff (hρ : Regular ρ) (v w : n → ℂ) : n → coords X :=
  let f := algebraMap ℂ (coords X)
  ((generic X).map hρ).gl.val *ᵥ (f ∘ v) - (f ∘ w)

def equationIdeal (hρ : Regular ρ) (v w : n → ℂ) : Ideal (coords X) :=
  Ideal.span (range (equationCoeff hρ v w))

theorem hom_equationCoeff (hρ : Regular ρ) (v w : n → ℂ)
    (x : TestPoint X A) (i : n) :
    x.hom (equationCoeff hρ v w i) =
      ((x.map hρ).gl.val *ᵥ (algebraMap ℂ A ∘ v)) i - algebraMap ℂ A (w i) := by
  simp [equationCoeff, mulVec, dotProduct]
  rfl

theorem equationCoeff_apply (hρ : Regular ρ) (v w : n → ℂ) (i : n) (x : X) :
    (equationCoeff hρ v w i).val x = ((ρ x).val *ᵥ v) i - w i := by
  have := hom_equationCoeff hρ v w (TestPoint.of ℂ x) i
  rwa [map_of, gl_of_complex] at this

theorem solves_equationIdeal {hρ : Regular ρ} {v w : n → ℂ} {x : TestPoint X A} :
    x.Solves (equationIdeal hρ v w) ↔
      (x.map hρ).gl.val *ᵥ (algebraMap ℂ A ∘ v) = algebraMap ℂ A ∘ w := by
  simp [equationIdeal, solves_span, hom_equationCoeff, sub_eq_zero, funext_iff]

theorem mem_zeroLocus_equationIdeal {hρ : Regular ρ} {v w : n → ℂ} {x : X} :
    x ∈ zeroLocus (equationIdeal hρ v w) ↔ (ρ x).val *ᵥ v = w := by
  rw [← solves_of_complex, solves_equationIdeal, map_of, gl_of_complex]
  rfl

variable [Group X] [RegularMul X] [RegularInv X]

theorem heapIdeal_equation_of (hρ : Regular ρ)
    (hr : ∀ x y z, ρ (x*y⁻¹*z) = ρ x * (ρ y)⁻¹ * ρ z) (v w : n → ℂ) :
    HeapIdeal (equationIdeal hρ v w) where
  heap₀ := by
    intro S _ _ x y z
    simp only [solves_equationIdeal]
    intro hx hy hz
    rw [map_heap hρ hr, gl_mul, gl_mul, gl_inv, Units.val_mul, Units.val_mul,
      ← mulVec_mulVec, hz, ← mulVec_mulVec]
    nth_rw 1 [← hy]
    rw [mulVec_mulVec _ _ (y.map hρ).gl.val, Units.inv_mul, one_mulVec, hx]

theorem heapIdeal_equation {ρ : X →* GL n ℂ} (hρ : Regular ρ) (v w : n → ℂ) :
    HeapIdeal (equationIdeal hρ v w) :=
  heapIdeal_equation_of hρ (by intros; simp) v w

end

section

variable {ρ : X → GL m ℂ} {σ : X → GL n ℂ}

/-- Equations `ρ V = W σ`. -/
def intertwinerCoeff (hρ : Regular ρ) (hσ : Regular σ) (V W : Matrix m n ℂ) :
    Matrix m n (coords X) :=
  ((generic X).map hρ).gl.val * V.map (algebraMap ℂ (coords X)) -
    W.map (algebraMap ℂ (coords X)) * ((generic X).map hσ).gl.val

def intertwinerIdeal (hρ : Regular ρ) (hσ : Regular σ) (V W : Matrix m n ℂ) :
    Ideal (coords X) :=
  Ideal.span {f | ∃ i j, f = intertwinerCoeff hρ hσ V W i j}

theorem hom_intertwinerCoeff (hρ : Regular ρ) (hσ : Regular σ) (V W : Matrix m n ℂ)
    (x : TestPoint X A) (i : m) (j : n) :
    x.hom (intertwinerCoeff hρ hσ V W i j) =
      ((x.map hρ).gl.val * V.map (algebraMap ℂ A)) i j -
        (W.map (algebraMap ℂ A) * (x.map hσ).gl.val) i j := by
  simp [intertwinerCoeff, Matrix.mul_apply]
  rfl

theorem intertwinerCoeff_apply (hρ : Regular ρ) (hσ : Regular σ) (V W : Matrix m n ℂ)
    (i : m) (j : n) (x : X) :
    (intertwinerCoeff hρ hσ V W i j).val x =
      ((ρ x).val * V) i j - (W * (σ x).val) i j := by
  have := hom_intertwinerCoeff hρ hσ V W (TestPoint.of ℂ x) i j
  rwa [map_of, gl_of_complex, map_of, gl_of_complex] at this

theorem solves_intertwinerIdeal {hρ : Regular ρ} {hσ : Regular σ} {V W : Matrix m n ℂ}
    {x : TestPoint X A} :
    x.Solves (intertwinerIdeal hρ hσ V W) ↔
      (x.map hρ).gl.val * V.map (algebraMap ℂ A) =
        W.map (algebraMap ℂ A) * (x.map hσ).gl.val := by
  rw [intertwinerIdeal, solves_span]
  constructor
  · intro h
    ext i j
    rw [← sub_eq_zero, ← hom_intertwinerCoeff]
    exact h _ ⟨i,j,rfl⟩
  · rintro h _ ⟨i,j,rfl⟩
    rw [hom_intertwinerCoeff, h, sub_self]

theorem mem_zeroLocus_intertwinerIdeal {hρ : Regular ρ} {hσ : Regular σ}
    {V W : Matrix m n ℂ} {x : X} :
    x ∈ zeroLocus (intertwinerIdeal hρ hσ V W) ↔ (ρ x).val * V = W * (σ x).val := by
  rw [← solves_of_complex, solves_intertwinerIdeal, map_of, gl_of_complex,
    map_of, gl_of_complex]
  rfl

variable [Group X] [RegularMul X] [RegularInv X]

private theorem intertwiner_inverse {S : Type} [CommRing S]
    {V W : Matrix m n S} {g : GL m S} {h : GL n S}
    (he : g.val * V = W * h.val) :
    (g⁻¹).val * W = V * (h⁻¹).val := by
  calc
    _ = (g⁻¹).val * ((W * h.val) * (h⁻¹).val) := by rw [Matrix.mul_assoc W, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [← he, Matrix.mul_assoc g.val, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem heapIdeal_intertwiner_of (hρ : Regular ρ) (hσ : Regular σ)
    (hr : ∀ x y z, ρ (x*y⁻¹*z) = ρ x * (ρ y)⁻¹ * ρ z)
    (hs : ∀ x y z, σ (x*y⁻¹*z) = σ x * (σ y)⁻¹ * σ z) (V W : Matrix m n ℂ) :
    HeapIdeal (intertwinerIdeal hρ hσ V W) where
  heap₀ := by
    intro S _ _ x y z
    simp only [solves_intertwinerIdeal]
    intro hx hy hz
    rw [map_heap hρ hr, map_heap hσ hs]
    simp only [gl_mul, gl_inv, Units.val_mul]
    rw [Matrix.mul_assoc, hz, Matrix.mul_assoc, ← Matrix.mul_assoc ((y.map hρ).gl⁻¹).val,
      intertwiner_inverse hy, Matrix.mul_assoc (V.map _), ← Matrix.mul_assoc, hx,
      Matrix.mul_assoc, ← Matrix.mul_assoc (x.map hσ).gl.val]

theorem heapIdeal_intertwiner {ρ : X →* GL m ℂ} {σ : X →* GL n ℂ}
    (hρ : Regular ρ) (hσ : Regular σ) (V W : Matrix m n ℂ) :
    HeapIdeal (intertwinerIdeal hρ hσ V W) :=
  heapIdeal_intertwiner_of hρ hσ (by intros; simp) (by intros; simp) V W

end

/-! ## Descending polynomial equations -/

variable {K : Type} [Field K] [Algebra K ℂ]

namespace Cartier

variable {ι : Type}

open MvPolynomial (aeval)

/-- Contract membership of polynomial equations in ideals in the complex coordinate ring,
if all coefficients are rational over a common field. -/
theorem aeval_mem_map_iff [HasSigma X] [RationalFrame X]
    {g : ι → coords X} (hg : ZInducing fun x i => (g i).val x)
    (hr : ∀ i, EquivariantOver K (g i).val)
    {I : Ideal (MvPolynomial ι K)} {p : MvPolynomial ι K} :
    aeval g p ∈ I.map (aeval g) ↔ ∃ q ∈ I, aeval g q = aeval g p := by
  refine ⟨fun h => ?_, ?_⟩
  · let s : Set X := univ
    have hs : DefinedOver K s := definedOver_univ
    let f (i : ι) : rcoords K s :=
      ((regular_iff.mpr (g i).prop).restrict s).rcoord ((hr i).restrict s)
    have hf := ZInducing.surjective_aeval_rcoords (f := f) (hg.restrict s) hs
    have hval (q : MvPolynomial ι K) (x : s) :
        (aeval f q).val x = (aeval g q).val x.val := by
      rw [rcoord_mv_aeval_apply, coord_mv_aeval_apply]
      rfl
    have hres (q : MvPolynomial ι K) :
        rcoordsMap K s (aeval f q) = coordsRestrict s (aeval g q) :=
      Subtype.ext (funext (hval q))
    have hm : aeval f p ∈ I.map (aeval f) := by
      rw [← hs.rcoordsMap_mem_map_iff, hres, ← Ideal.mem_comap]
      refine Ideal.map_le_iff_le_comap.mpr ?_ h
      intro q hq
      rw [Ideal.mem_comap, Ideal.mem_comap, ← hres]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hq)
    obtain ⟨q,hq,hqp⟩ := (Ideal.mem_map_iff_of_surjective _ hf).mp hm
    refine ⟨q,hq,Subtype.ext (funext fun x => ?_)⟩
    simpa only [hval] using congrFun (congrArg Subtype.val hqp) (⟨x,trivial⟩ : s)
  · rintro ⟨q,hq,hqp⟩
    exact hqp ▸ Ideal.mem_map_of_mem _ hq

def glAEval (K : Type) [Field K] [Algebra K ℂ] (n : Type) [Fintype n] [DecidableEq n] :
    MvPolynomial (Bool × n × n) K →ₐ[K] coords (GL n ℂ) :=
  aeval (fun i => (regular_glEntries.apply i).coord)

theorem glAEval_apply (p : MvPolynomial (Bool × n × n) K) (g : GL n ℂ) :
    (glAEval K n p).val g = aeval (glEntries g) p :=
  coord_mv_aeval_apply _ _ _

theorem glAEval_mem_map_iff {I : Ideal (MvPolynomial (Bool × n × n) K)}
    (h : GLRelations K univ ≤ I) {p : MvPolynomial (Bool × n × n) K} :
    glAEval K n p ∈ I.map (glAEval K n) ↔ p ∈ I := by
  refine ⟨fun hp => ?_, fun hp => Ideal.mem_map_of_mem _ hp⟩
  obtain ⟨q,hq,he⟩ :=
    (aeval_mem_map_iff (g := fun i => (regular_glEntries.apply i).coord) zInducing_glEntries
      (fun i σ hσ x => congrFun (equivariantOver_glEntries σ hσ x) i)).mp hp
  change glAEval K n q = glAEval K n p at he
  have hpq : p - q ∈ I := h fun x _ => by
    rw [← glAEval_apply, map_sub, he, sub_self]
    rfl
  simpa using I.add_mem hpq hq

theorem eq_GLRelations {I : Ideal (MvPolynomial (Bool × n × n) K)}
    (h : GLRelations K univ ≤ I) {s : Set (GL n ℂ)}
    (he : I.map (glAEval K n) = vanishingIdeal s) :
    I = GLRelations K s := by
  ext p
  rw [← glAEval_mem_map_iff h, he, mem_vanishingIdeal, mem_GLRelations]
  simp only [glAEval_apply]

theorem eq_GLRelations_of_heap {I : Ideal (MvPolynomial (Bool × n × n) K)}
    (h : GLRelations K univ ≤ I) {s : Set (GL n ℂ)}
    (hI : HeapIdeal (I.map (glAEval K n))) (hs : zeroLocus (I.map (glAEval K n)) = s) :
    I = GLRelations K s :=
  eq_GLRelations h (hs ▸ hI.vanishingIdeal.symm)

end Cartier
end OAI.NumberTheory.Transcendence.Groups
