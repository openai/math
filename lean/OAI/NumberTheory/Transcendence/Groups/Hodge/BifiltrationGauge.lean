module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.BifiltrationFrame
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import Mathlib.LinearAlgebra.Projection

/-!
# Gauges for Hodge and weight filtrations

The inverse adapted basis gives coordinate equations for both projectors.
Composing with the comparison gives the corresponding gauge in Betti
coordinates. Both the gauge and its inverse are analytic in analytic families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.BifiltrationFrame

open Matrix

variable {n : Type} [Fintype n]

variable {A : Type} [CommRing A] [DecidableEq n]

/-- The inverse adapted basis after extension of scalars. -/
def coordinateChange {B : Type} [CommRing B] (b : BifiltrationFrame n A) (x : A →+* B) : GL n B :=
  (GeneralLinearGroup.map x b.basis)⁻¹

/-- Change from Betti coordinates to the common adapted basis. -/
def bettiGauge (b : BifiltrationFrame n A) (x : A →+* ℂ) (X : RSys ⊤ HT n) : GL n ℂ :=
  b.coordinateChange x * X.P

/-- The gauge law pins the biflag as giving *simultaneous*
trivialization — to constant coordinate flags — in de Rham and
Betti frames, including holomorphicity in the latter.

* Projector subbundles (specified here via fixed vectors) in de Rham frame
  are precisely the coordinate flags in the adapted frame.
* If `Realizes`, i.e. using actual projector ranges on systems:
  actual W and F on systems are the same coordinate flags
  in the adapted frame, after comparison.
* `bettiGauge` and inverse are holomorphic if the comparisons are.
-/
structure Splits (b : BifiltrationFrame n A) : Prop where
  algebraic {B : Type} [CommRing B] (x : A →+* B) (j : ℤ) :
    IsIdempotentElem ((b.W j).map x) ∧ IsIdempotentElem ((b.F j).map x) ∧
    (∀ v, (b.W j).map x *ᵥ v = v ↔ ∀ i, j < b.w i → ((b.coordinateChange x).val *ᵥ v) i = 0) ∧
    (∀ v, (b.F j).map x *ᵥ v = v ↔ ∀ i, b.p i < j → ((b.coordinateChange x).val *ᵥ v) i = 0)
  reads (x : A →+* ℂ) (X : RSys ⊤ HT n) (h : b.Realizes X x) (j : ℤ) (v) :
    (v ∈ X.W id j ↔ ∀ i, j < b.w i → ((b.bettiGauge x X).val *ᵥ v) i = 0) ∧
    (v ∈ X.F id j ↔ ∀ i, b.p i < j → ((b.bettiGauge x X).val *ᵥ v) i = 0)
  analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (t : V) (x : V → A →+* ℂ) (X : V → RSys ⊤ HT n)
    (hx : ∀ a, AnalyticAt ℂ (fun u => x u a) t)
    (hc : ∀ i j, AnalyticAt ℂ (fun u => (X u).P.val i j) t) (i j : n) :
    AnalyticAt ℂ (fun u => (b.bettiGauge (x u) (X u)).val i j) t ∧
    AnalyticAt ℂ (fun u => (b.bettiGauge (x u) (X u))⁻¹.val i j) t

section
variable {B : Type} [CommRing B]

private lemma fixed (m : GL n B) (s : n → Prop) [DecidablePred s] (v : n → B) :
    (m.val * diagonal (fun i => if s i then 1 else 0) * m⁻¹.val) *ᵥ v = v ↔
    ∀ i, ¬ s i → (m⁻¹.val *ᵥ v) i = 0 := by
  have inj : Function.Injective (m⁻¹.val *ᵥ ·) := by
    intro v w e
    simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      using congrArg (m.val *ᵥ ·) e
  rw [← inj.eq_iff]
  simp only [Matrix.mulVec_mulVec, ← mul_assoc, Units.inv_mul, one_mul]
  rw [← Matrix.mulVec_mulVec, funext_iff]
  refine forall_congr' fun i => ?_
  by_cases hi : s i <;> simp [hi, eq_comm, mulVec_diagonal, -Matrix.mulVec_mulVec]

omit [DecidableEq n] in
private lemma mem_range_iff_mulVec_eq_self (P : Matrix n n B) (hp : IsIdempotentElem P) (v : n → B) :
    v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v := by
  have hP : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, hp.eq]
  exact LinearMap.IsIdempotentElem.mem_range_iff hP

theorem splits (b : BifiltrationFrame n A) : b.Splits := by
  constructor
  case algebraic =>
    intro B _ x j
    refine ⟨(b.W_idempotent j).map x.mapMatrix, (b.F_idempotent j).map x.mapMatrix,
      fun v => ?_, fun v => ?_⟩
    · rw [W, ← map_projector, projector, fixed]; simp only [not_le]; rfl
    · rw [F, ← map_projector, projector, fixed]; simp only [not_le]; rfl
  case reads =>
    intro x X h j v
    rw [← X.P_mem_dRSub, h.weight, ← X.P_mem_dRSub (S := X.F ..), h.hodge]
    constructor
    · rw [mem_range_iff_mulVec_eq_self ((b.W j).map x) ((b.W_idempotent j).map x.mapMatrix),
        W, ← map_projector, projector, fixed]
      simp only [not_le, Matrix.mulVec_mulVec]; rfl
    · rw [mem_range_iff_mulVec_eq_self ((b.F j).map x) ((b.F_idempotent j).map x.mapMatrix),
        F, ← map_projector, projector, fixed]
      simp only [not_le, Matrix.mulVec_mulVec]; rfl
  case analytic =>
    intro V _ _ t x X hx hc
    have bettiGauge (i j : n) :
        AnalyticAt ℂ (fun u => (b.bettiGauge (x u) (X u)).val i j) t :=
      analyticAt_matrix_mul (fun u => (b.coordinateChange (x u)).val) _
        (fun i j => hx (b.basis⁻¹.val i j)) hc i j
    exact fun i j => ⟨bettiGauge i j, analyticAt_GL_inv _ bettiGauge i j⟩
end

end OAI.NumberTheory.Transcendence.Groups.BifiltrationFrame
