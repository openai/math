module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Completing a square given both outer gauges

Criterion by block vanishing on the two axes, and application to meromorphic
exchange (comaximal tags).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open Step

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  {x y : Step n E} {γ α : R}

private lemma det_eq (hγ : IsRegular γ) (hα : IsRegular α)
    (g a b c : MatFamily n E R)
    (h : x.shrink γ * g * y.shrink α = a * y.shrink α * b * x.shrink γ * c) (e : E) :
    (g e).det = (a e).det * (b e).det * (c e).det := by
  replace h := congrArg Matrix.det (congrFun h e)
  simp only [Pi.mul_apply, Matrix.det_mul] at h
  have hx : IsRegular ((x.shrink γ e).det) := by rw [det_shrink]; exact hγ.pow _
  have hy : IsRegular ((y.shrink α e).det) := by rw [det_shrink]; exact hα.pow _
  apply hx.left
  apply hy.right
  dsimp only
  rw [h]
  ac_rfl

lemma Square.Valid.det {d : Square n E R} (h : d.Valid x y γ α)
    (hγ : IsRegular γ) (hα : IsRegular α) (e : E) :
    (matrix d.g e).det = (matrix d.a e).det * (matrix d.b e).det * (matrix d.c e).det :=
  det_eq hγ hα _ _ _ _ h e

/-- Divisibility of the high-low block. -/
def Opens (x : Step n E) (γ : R) (m : MatFamily n E R) : Prop :=
  ∀ ⦃e i j⦄, x.High e i → ¬ x.High e j → γ ∣ m e i j

private lemma Opens.row {m : MatFamily n E R} (ho : Opens x γ m) (b : MatFamily n E R)
    {e i} (j) (hi : x.High e i) :
    γ ∣ (m * x.shrink γ * b) e i j := by
  rw [Pi.mul_apply, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  rw [Pi.mul_apply, shrink, Matrix.mul_diagonal]
  split
  · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · rename_i hk
    rw [mul_one]
    exact dvd_mul_of_dvd_left (ho hi hk) _

private lemma Opens.col {m : MatFamily n E R} (ho : Opens x.rev γ m) (b : MatFamily n E R)
    {e j} (i) (hj : x.High e j) :
    γ ∣ (b * (x.shrink γ * m)) e i j := by
  rw [Pi.mul_apply, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  rw [Pi.mul_apply, shrink, Matrix.diagonal_mul]
  split
  · exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  · rename_i hk
    rw [one_mul]
    refine dvd_mul_of_dvd_right (ho ?_ ?_) _
    · rwa [high_rev]
    · rwa [high_rev, not_not]

private lemma split (reg : PairReg γ α) (X : MatFamily n E R)
    (hl : ∀ e i j, y.High e i → α ∣ X e i j)
    (hr : ∀ e i j, x.High e j → γ ∣ X e i j) :
    ∃ b, X = y.shrink α * b * x.shrink γ := by
  have hentry (e i j) : ∃ z, X e i j =
      (if y.High e i then α else 1) * z * (if x.High e j then γ else 1) := by
    split_ifs with hi hj hj
    · obtain ⟨a, ha⟩ := hr e i j hj
      obtain ⟨b, rfl⟩ := reg.sep (ha ▸ hl e i j hi)
      exact ⟨b, ha.trans (mul_comm ..)⟩
    · obtain ⟨a, ha⟩ := hl e i j hi
      exact ⟨a, by rw [ha, mul_one]⟩
    · obtain ⟨a, ha⟩ := hr e i j hj
      exact ⟨a, by rw [ha, one_mul, mul_comm]⟩
    · simp
  choose b hb using hentry
  refine ⟨fun e => Matrix.of (b e), ?_⟩
  ext e i j
  simp only [Pi.mul_apply, shrink, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  exact hb e i j

theorem complete (reg : PairReg γ α) (g a c : Gauge n E R)
    (ha : Opens y α (matrix a⁻¹ * x.shrink γ * matrix g))
    (hc : Opens x.rev γ (matrix g * y.shrink α * matrix c⁻¹)) :
    ∃ b : Gauge n E R, (Square.mk g a b c).Valid x y γ α := by
  obtain ⟨b, hb⟩ : ∃ b, matrix a⁻¹ * x.shrink γ * matrix g * y.shrink α * matrix c⁻¹ =
      y.shrink α * b * x.shrink γ :=
    split reg _ (fun _ _ _ => ha.row _ _) (fun _ _ _ h => by
      simpa only [mul_assoc] using hc.col (matrix a⁻¹) _ h)
  have he : x.shrink γ * matrix g * y.shrink α = matrix a * y.shrink α * b * x.shrink γ * matrix c := by
    simpa only [mul_assoc, Gauge.matrix_inv_mul_matrix, mul_one, drop_matrix_inv] using
      congrArg (fun z => matrix a * z * matrix c) hb
  have hu (e) : IsUnit (b e) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hg : IsUnit (matrix g e).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (g e).isUnit
    rw [det_eq reg.fst reg.snd _ _ _ _ he] at hg
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hg)
  exact ⟨fun e => (hu e).unit, he⟩

def zoom (σ : E → Rˣ) : Gauge n E R :=
  fun e => Units.map (Matrix.scalar (Fin n)).toMonoidHom (σ e)

/-- First outer gauge, with `Γ` invertible lifting `γ` modulo `α`. -/
def outerA (x : Step n E) (Γ : Rˣ) (g : Gauge n E R) (σ : E → Rˣ) : Gauge n E R :=
  x.shrinkUnit Γ * g * (zoom σ)⁻¹

/-- Last outer gauge, with `A` invertible lifting `α` modulo `γ`. -/
def outerC (y : Step n E) (A : Rˣ) (g : Gauge n E R) (τ : E → Rˣ) : Gauge n E R :=
  (zoom τ)⁻¹ * g * y.shrinkUnit A

private lemma transportA {Γ : Rˣ} (hΓ : α ∣ γ - Γ.val)
    (x : Step n E) (g : Gauge n E R) (σ : E → Rˣ) (f : R →+* S) (hf : f α = 0) :
    MatFamily.map f (matrix (outerA x Γ g σ)⁻¹ * x.shrink γ * matrix g) =
      MatFamily.map f (matrix (zoom σ)) := by
  have he : f γ = f Γ.val := by
    have := map_dvd f hΓ
    rwa [hf, zero_dvd_iff, map_sub, sub_eq_zero] at this
  rw [map_mul, map_mul, map_shrink, he, ← map_shrink, ← map_mul, ← map_mul,
      ← matrix_shrinkUnit, ← map_mul, ← map_mul]
  simp [outerA, mul_assoc]

private lemma transportC {A : Rˣ} (hA : γ ∣ α - A.val)
    (y : Step n E) (g : Gauge n E R) (τ : E → Rˣ) (f : R →+* S) (hf : f γ = 0) :
    MatFamily.map f (matrix g * y.shrink α * matrix (outerC y A g τ)⁻¹) =
      MatFamily.map f (matrix (zoom τ)) := by
  have he : f α = f A.val := by
    have := map_dvd f hA
    rwa [hf, zero_dvd_iff, map_sub, sub_eq_zero] at this
  rw [map_mul, map_mul, map_shrink, he, ← map_shrink, ← map_mul, ← map_mul,
      ← matrix_shrinkUnit, ← map_mul, ← map_mul]
  simp [outerC, mul_assoc]

private lemma map_zoom (σ : E → Rˣ) (f : R →+* S) (e : E) :
    f.mapMatrix (matrix (zoom σ) e) = Matrix.scalar (Fin n) (f (σ e).val) := by
  change f.mapMatrix (Matrix.scalar _ (σ e).val) = _
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma open_zoom {σ : E → Rˣ} {m : MatFamily n E R}
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S), f γ = 0 →
      MatFamily.map f m = MatFamily.map f (matrix (zoom σ))) :
    Opens x γ m := by
  let f := Ideal.Quotient.mk (Ideal.span {γ})
  have hf : f γ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr dvd_rfl)
  intro e i j hi hj
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change MatFamily.map f m e i j = 0
  rw [h f hf, MatFamily.map_apply, map_zoom, Matrix.scalar_apply,
    Matrix.diagonal_apply_ne _ (show i ≠ j from fun h => hj (h ▸ hi))]

theorem meromorphic (x y : Step n E) (reg : PairReg γ α) (g : Gauge n E R)
    {Γ A : Rˣ} (hΓ : α ∣ γ - Γ.val) (hA : γ ∣ α - A.val) (σ τ : E → Rˣ) :
    ∃ b, (Square.mk g (outerA x Γ g σ) b (outerC y A g τ)).Valid x y γ α :=
  complete reg _ _ _ (open_zoom (transportA hΓ x g σ)) (open_zoom (transportC hA y g τ))

lemma Square.map_K_outer {d : Square n E R} {Γ : Rˣ} (hΓ : α ∣ γ - Γ.val)
    {σ : E → Rˣ} (ha : d.a = outerA x Γ d.g σ)
    {f : R →+* S} (hf : f α = 0) (e : E) :
    f.mapMatrix (d.K x γ e) = Matrix.scalar (Fin n) (f (σ e).val) := by
  change MatFamily.map f (d.K x γ) e = _
  rw [K, ha, transportA hΓ _ _ _ f hf, MatFamily.map_apply, map_zoom]

lemma Square.map_swap_T_outer {d : Square n E R} {A : Rˣ} (hA : γ ∣ α - A.val)
    {τ : E → Rˣ} (hc : d.c = outerC y A d.g τ)
    {f : R →+* S} (hf : f γ = 0) (e : E) :
    f.mapMatrix (d.swap.T y α e) = Matrix.scalar (Fin n) (f (τ e).val) := by
  change MatFamily.map f (matrix d.g * y.shrink α * matrix d.c⁻¹) e = _
  rw [hc, transportC hA _ _ _ f hf, MatFamily.map_apply, map_zoom]

lemma Square.Coheres.block {d d' : Square n E R} {P Q U V}
    (h : d.Coheres d' (x := x) (y := y) (γ := γ) (α := α) P Q U V)
    (hd : d.Valid x y γ α) (hd' : d'.Valid x y γ α)
    (reg : IsRegular α) (f : R →+* S) (hf : f α = 0) (e : E) (hi : Bool) :
    Edge.toBlock f hf e hi U * f.mapMatrix (y.block e hi (d.K x γ)) =
      f.mapMatrix (y.block e hi (d'.K x γ)) * Edge.toBlock f hf e hi Q := by
  change f.mapMatrix (y.block e hi (matrix U.src)) * _ = _
  rw [← U.across.map_block_mul e (hd.across reg) hf, h.K,
    (hd'.across reg).map_block_mul e Q.across hf]
  rfl

lemma PairReg.of_lift (hγ : IsRegular γ) (hα : IsRegular α)
    {Γ : Rˣ} (hΓ : α ∣ γ - Γ.val) :
    PairReg γ α := by
  refine ⟨hγ, hα, ?_⟩
  intro x hx
  have h : α ∣ Γ.val * x := by
    simpa only [sub_mul, sub_sub_cancel] using dvd_sub hx (dvd_mul_of_dvd_left hΓ x)
  simpa using dvd_mul_of_dvd_right h Γ⁻¹.val

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
