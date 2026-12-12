module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredOperatorTests
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerFrames
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Blocks

/-! # Kummer-pair tests for differential order

Tensoring a family of tests with two Kummer frames detects one more order.
The two off-diagonal placements cancel on the input, while their output in
the lowest degree reads the commutator up to a nonzero scalar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Schanuel.Osculation Schanuel.Specialization
open PowerSeries Matrix
open scoped Kronecker

variable {k : IntermediateField ℚ ℂ} {e I σ : Type}

local notation "A" => PowerSeries k
local notation "B" => PowerSeries ℂ
local notation "liftA" => Schanuel.Osculation.lift

namespace KummerPair

abbrev Index := Fin 2 × Fin 2
def left : Index := (1, 0)
def right : Index := (0, 1)
def IsOffDiagonal (s : Index) : Prop := s = left ∨ s = right

private lemma isOffDiagonal_left : IsOffDiagonal left := Or.inl rfl
private lemma isOffDiagonal_right : IsOffDiagonal right := Or.inr rfl

section
variable {R : Type*} [CommRing R] [DecidableEq I]

variable [Fintype I]

private lemma project_mul {J : Type*} (s : Index) (M : Matrix (I × Index) J R) (i j) :
    (Slices.project I s * M : Matrix I J R) i j = M (i, s) j := by
  simp [Slices.project, Slices.inject, Matrix.mul_apply]

private lemma project_mul_transpose (s : Index) :
    (Slices.project I s) * (Slices.project I s)ᵀ = (1 : Matrix I I R) := by
  ext
  rw [project_mul]
  simp [Slices.project, Slices.inject, Matrix.one_apply]

def pairFrame (F : Frame I R) (x y : R) : Frame (I × Index) R :=
  tensorFrame F (tensorFrame (kummerFrame x) (kummerFrame y))

/-- Opposite placements in the two off-diagonal slots. Contracting at
index `(0, 0)` reads the row `y • w - x • v`. -/
def pairedRow (v w : I → R) : I × Index → R :=
  (w ᵥ* (Slices.project I right)) - (v ᵥ* (Slices.project I left))

lemma pairedRow_vecMul (v w : I → R) (F : Frame I R) (x y : R) (i s) :
    (pairedRow v w ᵥ* (pairFrame F x y).mat) (i,s) =
      ((kummerShear x).val 0 s.1 * (kummerShear y).val 1 s.2) * (w ᵥ* F.mat) i -
      ((kummerShear x).val 1 s.1 * (kummerShear y).val 0 s.2) * (v ᵥ* F.mat) i := by
  rw [pairedRow, sub_vecMul, vecMul_vecMul, vecMul_vecMul, pairFrame, tensorFrame_mat, tensorFrame_mat]
  simp only [Pi.sub_apply, vecMul, dotProduct, project_mul]
  change ((∑ j : I, w j * (F.mat j i *
      ((kummerShear x).val 0 s.1 * (kummerShear y).val 1 s.2))) -
    (∑ j : I, v j * (F.mat j i *
      ((kummerShear x).val 1 s.1 * (kummerShear y).val 0 s.2)))) = _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1 <;> rw [mul_assoc, mul_comm]

lemma pairedRow_mem_dualFiltration_iff (v w : I → R) (F : Frame I R) (x y : R) (p : ℕ) :
    pairedRow v w ∈ dualFiltration (pairFrame F x y) p ↔
      y • w - x • v ∈ dualFiltration F p ∧ w ∈ dualFiltration F (p-1) ∧ v ∈ dualFiltration F (p-1) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · simpa [pairedRow_vecMul, kummerShear, sub_vecMul, smul_vecMul] using
        h (i,0,0) (show F.degree i < p from hi)
    · simpa [pairedRow_vecMul, kummerShear] using h (i,0,1) (show F.degree i + 1 < p by omega)
    · simpa [pairedRow_vecMul, kummerShear] using h (i,1,0) (show F.degree i + 1 < p by omega)
  · rintro ⟨h, hw, hv⟩ ⟨i,a,b⟩ hi
    change F.degree i + (a.val + b.val) < p at hi
    rw [pairedRow_vecMul]
    by_cases e : a = 0 ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := e
      simpa [kummerShear, sub_vecMul, smul_vecMul] using h i (by simpa using hi)
    · have lt : F.degree i < p - 1 := by omega
      rw [hw i lt, hv i lt, mul_zero, mul_zero, sub_zero]

end

/-- The series in the Kummer factors. -/
def scaledLog (c : ℂ) (u : k) : B :=
  C c * logLine (u : ℂ)

lemma scaledLog_zero (c : ℂ) : scaledLog c (0 : k) = 0 := by
  rw [scaledLog, IntermediateField.coe_zero, ← logSlope_mul, logSlope_zero, zero_mul, mul_zero]

lemma scaledLog_one_ne_zero {c : ℂ} (hc : c ≠ 0) : scaledLog c (1 : k) ≠ 0 := by
  rw [scaledLog, IntermediateField.coe_one]
  exact mul_ne_zero (by simpa) logLine_one_ne_zero

lemma scaledLog_eq_mul_logSlope (c : ℂ) (u : k) :
    scaledLog c u = scaledLog c (1 : k) * liftA (logSlope u) := by
  rw [scaledLog, scaledLog, IntermediateField.coe_one, mul_assoc,
      mul_comm (logLine _), Schanuel.Osculation.lift, map_logSlope, logSlope_mul]
  rfl

variable [Fintype I] [DecidableEq I]

/-- Adjoin both Kummer factors with slopes in the field `k`. -/
def extendTests (k : IntermediateField ℚ ℂ) (c : ℂ) (b : FilteredTests e I) :
    FilteredTests e (I × Index) where
  frames := {G | ∃ F ∈ b.frames, ∃ x y : k,
    G = pairFrame F (scaledLog c x) (scaledLog c y)}
  wirings := AddSubgroup.closure {N | ∃ M ∈ b.wirings, ∃ s, IsOffDiagonal s ∧ N = M * (Slices.project I s)}

section

variable (k : IntermediateField ℚ ℂ) (c : ℂ) (b : FilteredTests e I)

def embedWiring {s : Index} (o : IsOffDiagonal s) (M : b.wirings) : (extendTests k c b).wirings :=
  ⟨M.val * (Slices.project I s), AddSubgroup.subset_closure ⟨_, M.property, s, o, rfl⟩⟩

def embedWirings {s : Index} (o : IsOffDiagonal s) (W : σ →₀ b.wirings) :
    σ →₀ (extendTests k c b).wirings :=
  W.mapRange (embedWiring k c b o) (Subtype.ext (Matrix.zero_mul _))

variable [Fintype e]

local notation "icast" => Int.castRingHom B

lemma vecMul_embedWiring {s : Index} (o : IsOffDiagonal s) (M : b.wirings) (v : e → B) :
    v ᵥ* (embedWiring k c b o M).val.map icast =
      (v ᵥ* M.val.map icast) ᵥ* (Slices.project I s) := by
  simp only [embedWiring, Matrix.map_mul, Slices.map_project, vecMul_vecMul]

lemma place_embedWirings {s : Index} (o : IsOffDiagonal s) (W : σ →₀ b.wirings)
    (u : σ → e → B) :
    (extendTests k c b).place u (embedWirings k c b o W) = b.place u W ᵥ* (Slices.project I s) := by
  rw [embedWirings, FilteredTests.place_sum, Finsupp.sum_mapRange_index (by simp),
    FilteredTests.place_sum]
  simp_rw [vecMul_embedWiring]
  exact (Matrix.sum_vecMul ..).symm

end

lemma right_mem_dualFiltration_succ_iff (w : I → B) (F : Frame I B) (p : ℕ) :
    w ᵥ* (Slices.project I right) ∈ dualFiltration (pairFrame F 0 0) (p+1) ↔ w ∈ dualFiltration F p := by
  simpa [pairedRow] using pairedRow_mem_dualFiltration_iff 0 w F 0 0 (p+1)

lemma right_mem_dualFiltration_iff (w : I → B) (F : Frame I B) (p : ℕ) {y : B} (hy : y ≠ 0) :
    w ᵥ* (Slices.project I right) ∈ dualFiltration (pairFrame F 0 y) p ↔ w ∈ dualFiltration F p := by
  rw [show w ᵥ* (Slices.project I right) = pairedRow 0 w by simp [pairedRow], pairedRow_mem_dualFiltration_iff,
    zero_smul, sub_zero]
  exact ⟨fun h => mem_dualFiltration_of_smul_mem hy h.1,
    fun h => ⟨Submodule.smul_mem _ _ h, dualFiltration_antitone F (Nat.sub_le ..) h,
      Submodule.zero_mem _⟩⟩

variable {c : ℂ} {b : FilteredTests e I} [Fintype e]

lemma hasInjectiveTest_extend [DecidableEq e] (u : σ → e → B) (p)
    (h : b.HasInjectiveTest p u) : (extendTests k c b).HasInjectiveTest (p+1) u := by
  obtain ⟨F,hF,M,S,hS,in_step⟩ := h
  refine ⟨pairFrame F 0 0, ⟨_, hF, 0, 0, by simp [scaledLog_zero]⟩,
    embedWiring k c b isOffDiagonal_right M, (Slices.project I right)ᵀ * S, ?_, fun v => ?_⟩
  · simp only [embedWiring]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Slices.project I _), project_mul_transpose, Matrix.one_mul, hS]
  · rw [vecMul_embedWiring, right_mem_dualFiltration_succ_iff]
    exact in_step v

lemma passes_of_extend_succ {u : σ → e → B} (p q t)
    (pass : (extendTests k c b).Passes (p+1) (q+1) u t) : b.Passes p q u t := by
  intro F hF W h
  have := pass (pairFrame F 0 0) ⟨_, hF, 0, 0, by simp [scaledLog_zero]⟩
    (embedWirings k c b isOffDiagonal_right W)
  simpa only [place_embedWirings, right_mem_dualFiltration_succ_iff, h, forall_true_left] using this

lemma passes_of_extend (hc : c ≠ 0) {u : σ → e → B} (p q t)
    (pass : (extendTests k c b).Passes p q u t) : b.Passes p q u t := by
  intro F hF W h
  have := pass (pairFrame F 0 (scaledLog c (1:k))) ⟨_, hF, 0, 1, by rw [scaledLog_zero]⟩
    (embedWirings k c b isOffDiagonal_right W)
  rw [place_embedWirings, right_mem_dualFiltration_iff _ _ _ (scaledLog_one_ne_zero hc),
      place_embedWirings, right_mem_dualFiltration_iff _ _ _ (scaledLog_one_ne_zero hc)] at this
  exact this h

lemma passes_mulComm (hc : c ≠ 0) {u : (e → A) → e → B}
    (sm : ∀ (a : A) v, u (a • v) = liftA a • u v)
    (p q) (T : Operator k e) (pass : (extendTests k c b).Passes (p+1) q u T) (x : k) :
    b.Passes p q u (mulComm (logSlope x) T) := by
  intro F hF W h
  let a := logSlope x
  let f := fun v : e → A => a • v
  -- Place the negative wiring on the left and the scaled wiring on the right.
  have both := pass (pairFrame F (scaledLog c x) (scaledLog c (1:k))) ⟨_, hF, x, 1, rfl⟩
    (embedWirings k c b isOffDiagonal_right (W.mapDomain f) - embedWirings k c b isOffDiagonal_left W)
  simp only [map_sub, place_embedWirings, FilteredTests.place_mapDomain] at both
  rw [← pairedRow, ← pairedRow, pairedRow_mem_dualFiltration_iff, pairedRow_mem_dualFiltration_iff, Nat.add_sub_cancel] at both
  -- Input condition on the rescaled variables
  have eq : b.place (u ∘ f) W = liftA a • b.place u W := by
    rw [show u ∘ f = liftA a • u from funext (sm a)]
    exact map_smul (b.placed W) _ _
  rw [eq, scaledLog_eq_mul_logSlope c x, mul_smul, sub_self, mul_smul, ← smul_sub] at both
  have out := (both ⟨Submodule.zero_mem _, Submodule.smul_mem _ _ h, h⟩).1
  -- The output condition is the filtration test for the commutator.
  change b.placed W (T ∘ f - liftA a • ⇑T) ∈ dualFiltration F q
  rw [map_sub, map_smul]
  exact mem_dualFiltration_of_smul_mem (scaledLog_one_ne_zero hc) out

theorem increasesOrder [DecidableEq e] (hc : c ≠ 0) (u : (e → A) → e → B)
    (sm : ∀ (a : A) v, u (a • v) = liftA a • u v) :
    IncreasesOrder u b (extendTests k c b) 1 where
  injectiveTest := hasInjectiveTest_extend u
  pass_lowered := passes_of_extend_succ
  pass_original := passes_of_extend hc
  passes_commutators p q T pass w l := by
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
    exact passes_mulComm hc sm p q T pass x

end KummerPair

/-! ## Equivariance under the weight action

The integral wirings intertwine the action on the larger frame with the
action on the original coordinates twisted by the Kummer weight.
-/

section
variable [Fintype I] [DecidableEq I] [Fintype e]
variable {R : Type*} [CommRing R]

local notation "icast" => Int.castRingHom R

/-- The wirings intertwine the given actions after extension of scalars. -/
def FilteredTests.Intertwines (b : FilteredTests e I) (E : Matrix e e R) (H : Matrix I I R) : Prop :=
  ∀ M ∈ b.wirings, E * M.map icast = M.map icast * H

lemma FilteredTests.intertwines_of_generators {b : FilteredTests e I} {E : Matrix e e R} {H : Matrix I I R}
    {S : Set (Matrix e I ℤ)} (g : b.wirings = AddSubgroup.closure S)
    (h : ∀ M ∈ S, E * M.map icast = M.map icast * H) :
    b.Intertwines E H := by
  intro M m
  rw [g] at m
  induction m using AddSubgroup.closure_induction with
  | mem _ hm => exact h _ hm
  | zero => simp
  | add _ _ _ _ u v =>
    rw [Matrix.map_add _ (_root_.map_add _), Matrix.mul_add, Matrix.add_mul, u, v]
  | neg _ _ u =>
    rw [Matrix.map_neg, Matrix.mul_neg, Matrix.neg_mul, u]
    exact _root_.map_neg _

namespace KummerPair

lemma weightTensor_apply (s : Index) (o : IsOffDiagonal s) (r : R) (t : Index) :
    (kummerWeightMatrix r ⊗ₖ kummerWeightMatrix r) s t = if t = s then r else 0 := by
  obtain ⟨i,j⟩ := t
  rcases o with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    simp [kroneckerMap_apply, left, right, kummerWeightMatrix]

lemma project_mul_weightTensor {s : Index} (o : IsOffDiagonal s) (H : Matrix I I R) (r : R) :
    (Slices.project I s) * (H ⊗ₖ (kummerWeightMatrix r ⊗ₖ kummerWeightMatrix r)) = r • (H * (Slices.project I s)) := by
  ext i ⟨j,t⟩
  rw [project_mul]
  change H i j * (kummerWeightMatrix r ⊗ₖ kummerWeightMatrix r) s t = _
  rw [weightTensor_apply s o, Matrix.smul_apply, Matrix.mul_apply]
  by_cases h : t = s <;> simp [Slices.project, Slices.inject, h, mul_comm]

lemma intertwines_extend {b : FilteredTests e I} {c : ℂ}
    {E : Matrix e e R} {H : Matrix I I R} (h : b.Intertwines E H) (r : R) :
    (extendTests k c b).Intertwines (r • E) (H ⊗ₖ (kummerWeightMatrix r ⊗ₖ kummerWeightMatrix r)) := by
  apply FilteredTests.intertwines_of_generators rfl
  rintro _ ⟨M,m,s,o,rfl⟩
  rw [Matrix.map_mul, Slices.map_project, Matrix.smul_mul, ← Matrix.mul_assoc, h M m,
    Matrix.mul_assoc, Matrix.mul_assoc, project_mul_weightTensor o, Matrix.mul_smul]

end KummerPair
end

end OAI.NumberTheory.Transcendence.IteratedPeriods
