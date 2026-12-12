module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis

/-! # Gauges

Here we use only the concrete Betti realizations.

* `Cell.HC` complexified rational Betti.
* `BaseGauge`: a system of endomorphisms of all `HC` respecting functoriality,
  suspension, cross product, and unit.
* `Gauge`: the group of such automorphisms.
* Coordinate matrices: `BaseGauge.matrix` and `Gauge.gl`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Function Matrix Module
open scoped TensorProduct Kronecker

namespace OAI.NumberTheory.Transcendence
variable {K : Type} [Field K] (s : K →+* ℂ)
variable {X Y : Cell (SchFT K)} {i j k t : ℤ}

namespace Cell

/-- Complexified rational Betti. -/
abbrev HC (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :=
  ℂ ⊗[ℚ] (X.HB (Sp.pt s) ℚ i)

abbrev pullC (i : ℤ) (f : X ⟶ Y) : Y.HC s i →ₗ[ℂ] X.HC s i :=
  (pullB (Sp.pt s) ℚ i f).baseChange ℂ

abbrev shiftC (X : Cell (SchFT K)) (s : K →+* ℂ) (h : t+j=i) :
    (X.shift t).HC s i ≃ₗ[ℂ] X.HC s j :=
  (X.shiftB (Sp.pt s) ℚ h).baseChange ℚ ℂ _ _

abbrev crossC (h : i+j=k) :
    X.HC s i →ₗ[ℂ] Y.HC s j →ₗ[ℂ] (X ⊗ Y).HC s k :=
  (crossB (Sp.pt s) ℚ h).baseChange₂ ℂ

def oneC : (𝟙_ (Cell (SchFT K))).HC s 0 :=
  1 ⊗ₜ[ℚ] unitB (Sp.pt s) ℚ 1

end Cell

open Cell

/-- A system of endomorphisms of complexified rational Betti. -/
@[ext]
structure BaseGauge where
  act (X : Cell (SchFT K)) (i : ℤ) : Module.End ℂ (X.HC s i)
  pull {X Y : Cell (SchFT K)} (f : X ⟶ Y) (i : ℤ) (x) :
    act X i (pullC s i f x) = pullC s i f (act Y i x)
  shift (X : Cell (SchFT K)) {t j i : ℤ} (h : t + j = i) (x) :
    act X j (X.shiftC s h x) = X.shiftC s h (act (X.shift t) i x)
  cross {X Y : Cell (SchFT K)} {i j k : ℤ} (h : i+j=k) (x : X.HC s i) (y : Y.HC s j) :
    act _ k (crossC s h x y) = crossC s h (act X i x) (act Y j y)
  unit : act _ 0 (oneC s) = oneC s


/-- An automorphism of complexified rational Betti. -/
@[ext]
structure Gauge extends BaseGauge s where
  bijective (X : Cell (SchFT K)) (i : ℤ) : Bijective (act X i)

variable {s}

namespace BaseGauge

instance : One (BaseGauge s) := ⟨{
  act := fun _ _ => LinearMap.id
  pull := by intros; rfl
  shift := by intros; rfl
  cross := by intros; rfl
  unit := rfl }⟩

instance : Mul (BaseGauge s) := ⟨fun g h => {
  act := fun X i => g.act X i ∘ₗ h.act X i
  pull := by intros; simp only [LinearMap.comp_apply, pull]
  shift := by intros; simp only [LinearMap.comp_apply, shift]
  cross := by intros; simp only [LinearMap.comp_apply, cross]
  unit := by simp only [LinearMap.comp_apply, unit] }⟩

instance : Monoid (BaseGauge s) where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

variable (g h : BaseGauge s) (X) (i)

@[simp] lemma one_act :
    (1 : BaseGauge s).act X i = LinearMap.id := rfl

@[simp] lemma mul_act : (g*h).act X i = g.act X i ∘ₗ h.act X i := rfl

end BaseGauge


namespace Gauge
variable (g h : Gauge s)

instance : One (Gauge s) := ⟨⟨1, fun _ _ => bijective_id⟩⟩
instance : Mul (Gauge s) := ⟨fun g h =>
  ⟨g.toBaseGauge * h.toBaseGauge,
    fun _ _ => (g.bijective ..).comp (h.bijective ..)⟩⟩

@[simp] lemma one_toBaseGauge : (1 : Gauge s).toBaseGauge = 1 := rfl
@[simp] lemma mul_toBaseGauge :
    (g*h).toBaseGauge = g.toBaseGauge * h.toBaseGauge := rfl

def equiv (X : Cell (SchFT K)) (i : ℤ) : X.HC s i ≃ₗ[ℂ] X.HC s i :=
  .ofBijective _ (g.bijective X i)

private lemma act_equiv_symm (x) :
    g.act X i ((g.equiv X i).symm.toLinearMap x) = x :=
  (g.equiv X i).apply_symm_apply x

instance : Inv (Gauge s) := ⟨fun g => {
  act X i := (g.equiv X i).symm.toLinearMap
  pull f i x := (g.bijective _ _).1 (by rw [act_equiv_symm, g.pull, act_equiv_symm])
  shift X _ _ _ h x := (g.bijective _ _).1 (by rw [act_equiv_symm, g.shift, act_equiv_symm])
  cross h x y := (g.bijective _ _).1 (by
    rw [act_equiv_symm, g.cross, act_equiv_symm, act_equiv_symm])
  unit := (g.bijective _ _).1 (by rw [act_equiv_symm, g.unit])
  bijective X i := (g.equiv X i).symm.bijective }⟩


instance : Group (Gauge s) where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  inv_mul_cancel g := Gauge.ext (funext fun X => funext fun i =>
    LinearMap.ext (g.equiv X i).symm_apply_apply)

@[simp] lemma act_inv_act (x) : g.act X i (g⁻¹.act X i x) = x :=
  g.act_equiv_symm _

@[simp] lemma inv_act_act (x) : g⁻¹.act X i (g.act X i x) = x :=
  (g.equiv X i).symm_apply_apply _

end Gauge

variable {n : Type} [DecidableEq n] [Fintype n]

namespace BaseGauge
variable (g h : BaseGauge s)

/-- Matrix on `(X,i)` in the basis `b`. -/
def matrix (X : Cell (SchFT K)) (i : ℤ)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    Matrix n n ℂ :=
  LinearMap.toMatrix (b.baseChange ℂ) (b.baseChange ℂ) (g.act X i)

variable (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))

@[simp] lemma one_matrix : (1 : BaseGauge s).matrix X i b = 1 :=
  LinearMap.toMatrix_id _

@[simp] lemma mul_matrix :
    (g*h).matrix X i b = g.matrix X i b * h.matrix X i b :=
  LinearMap.toMatrix_comp (b.baseChange ℂ) (b.baseChange ℂ) (b.baseChange ℂ)
    (g.act X i) (h.act X i)

lemma matrix_mulVec (x) :
    g.matrix X i b *ᵥ (b.baseChange ℂ).equivFun x =
      (b.baseChange ℂ).equivFun (g.act X i x) :=
  LinearMap.toMatrix_mulVec_equivFun ..

end BaseGauge

namespace Gauge
variable (g h : Gauge s)

/-- Matrix as a unit. -/
def gl (X : Cell (SchFT K)) (i : ℤ)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) : GL n ℂ :=
  (g.equiv X i).toGL (b.baseChange ℂ) (b.baseChange ℂ)

variable (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))

lemma val_gl : (g.gl X i b).val = g.matrix X i b := rfl

@[simp] lemma one_gl : (1 : Gauge s).gl X i b = 1 :=
  Units.ext (BaseGauge.one_matrix b)

@[simp] lemma mul_gl :
    (g*h).gl X i b = g.gl X i b * h.gl X i b :=
  Units.ext (BaseGauge.mul_matrix _ _ b)

@[simp] lemma inv_gl : (g⁻¹).gl X i b = (g.gl X i b)⁻¹ :=
  Units.ext rfl

end Gauge

end OAI.NumberTheory.Transcendence
