module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Complete

/-!
# Probe criterion

Read transport in the quotient by the second tag, dualizing if
needed so that the second leg moves downwards. The second flag
is read by a single row (`probe`). After transportation this
row should be a scalar multiple of the new second-step probe in
its new position.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open Step
open scoped Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  (x y : Step n E)

/-- Complementary diagonal factor. -/
def drip (γ : R) (i : Fin n) : R :=
  if x.blockPred y.factor y.down i then 1 else γ

lemma drip_map (f : R →+* S) (γ) (i) : drip x y (f γ) i = f (drip x y γ i) := by
  simp [drip, apply_ite f]

lemma drip_mul (γ : R) (i) : drip x y γ i * drip x.rev y γ i = γ := by
  cases h : y.down <;> simp [drip, h, blockPred, high_rev] <;> split <;> simp [*]

/-- Matrix at the numbered factor, dualizing if necessary. -/
def lens : Gauge n E R →* Matrix (Fin n) (Fin n) R where
  toFun g := if y.down then matrix g y.factor else (matrix g⁻¹ y.factor)ᵀ
  map_one' := by simp
  map_mul' g h := by cases y.down <;> simp

lemma lens_apply (g : Gauge n E R) :
    lens y g = if y.down then matrix g y.factor else (matrix g⁻¹ y.factor)ᵀ := rfl

lemma lens_probe (g : Gauge n E R) (i) :
    lens y g⁻¹ y.zeroIdx i = probe y g i := by
  rw [lens_apply, probe, inv_inv]; split <;> rfl

lemma probe_dot (g : Gauge n E R) (j) :
    ∑ i, probe y g i * lens y g i j = if y.zeroIdx = j then 1 else 0 := by
  simp_rw [← lens_probe]
  rw [← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one, Matrix.one_apply]

lemma probe_spans (g : Gauge n E R) : Ideal.span (Set.range (probe y g)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have e := probe_dot y g y.zeroIdx
  rw [ite_eq_left rfl] at e
  rw [← e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)

/-- Return transport matrix read in the moving step factor.
For `y.down`, this is K'; otherwise K-transpose. -/
def look (γ : R) (g a : Gauge n E R) :=
  lens y g⁻¹ * Matrix.diagonal (drip x y γ) * lens y a

lemma look_mul (γ : R) (g a : Gauge n E R) :
    look x y γ g a * look x.rev y γ a g = γ • 1 := by
  have e : Matrix.diagonal (drip x y γ) * Matrix.diagonal (drip x.rev y γ) = γ • 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
    split <;> simp [drip_mul]
  unfold look
  simp only [← mul_assoc]
  rw [mul_assoc _ (lens y a), ← map_mul, mul_inv_cancel, map_one, mul_one,
      mul_assoc (lens y _), e, mul_smul_comm, mul_one, smul_mul_assoc,
      ← map_mul, inv_mul_cancel, map_one]

lemma look_eq (γ : R) (g a : Gauge n E R) :
    look x y γ g a =
    if y.down then (matrix g⁻¹ * x.rev.shrink γ * matrix a) y.factor
    else ((matrix a⁻¹ * x.shrink γ * matrix g) y.factor)ᵀ := by
  rw [look, lens_apply, lens_apply, inv_inv]
  cases e : y.down
  · have h : Matrix.diagonal (drip x y γ) = (x.shrink γ y.factor)ᵀ := by
      simp [shrink, drip, e, blockPred]
    simp [h, mul_assoc]
  · have h : Matrix.diagonal (drip x y γ) = (x.rev.shrink γ y.factor) := by
      simp [shrink, drip, e, blockPred, high_rev]
    simp [h]

/-- Probe equation. -/
def Seen (γ : R) (g a : Gauge n E R) (δ : R) : Prop :=
  ∀ i, probe y g i * drip x y γ i = δ * probe y a i

variable {x y} {γ δ : R} {g a : Gauge n E R}

lemma seen_iff :
    Seen x y γ g a δ ↔
    ∀ j, look x y γ g a y.zeroIdx j = if y.zeroIdx = j then δ else 0 := by
  constructor
  · intro h j
    rw [look, Matrix.mul_apply]
    unfold Seen at h
    simp_rw [Matrix.mul_diagonal, lens_probe, h, mul_assoc]
    rw [← Finset.mul_sum, probe_dot]; split <;> simp
  · intro h i
    have e : ((look x y γ g a) * (lens y a⁻¹)) y.zeroIdx i = _ := Matrix.mul_apply
    simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e

    rwa [look, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
      Matrix.mul_diagonal, lens_probe, lens_probe] at e

def drop (x y : Step n E) (γ : R) (g a : Gauge n E R) : R :=
  look x y γ g a y.zeroIdx y.zeroIdx

def Clear (x y : Step n E) (γ : R) (g a : Gauge n E R) : Prop :=
  ∀ j, y.zeroIdx ≠ j → look x y γ g a y.zeroIdx j = 0

lemma Clear.seen (hc : Clear x y γ g a) : Seen x y γ g a (drop x y γ g a) :=
  seen_iff.mpr fun j => by
    split
    · subst j; rfl
    · exact hc _ ‹_›

lemma Seen.clear (h : Seen x y γ g a δ) : Clear x y γ g a :=
  fun j hj => (seen_iff.mp h j).trans (ite_eq_right hj)

lemma Seen.back_eq (h : Seen x y γ g a δ) (j) :
    δ * look x.rev y γ a g y.zeroIdx j = if y.zeroIdx = j then γ else 0 := by
  have e : ((look x y γ g a) * (look x.rev y γ a g)) y.zeroIdx j = _ := Matrix.mul_apply
  rw [look_mul] at e
  simpa [seen_iff.mp h, ite_mul, Matrix.one_apply] using e.symm

lemma Seen.mul (h : Seen x y γ g a δ) : δ * drop x.rev y γ a g = γ :=
  (h.back_eq _).trans (ite_eq_left rfl)

lemma Clear.back (hc : Clear x y γ g a) (reg : IsRegular γ) :
    Clear x.rev y γ a g := by
  intro j hj
  apply reg.left
  beta_reduce
  rw [mul_zero]
  refine (congrArg (· * _) hc.seen.mul.symm).trans ?_
  rw [mul_comm _ (drop x.rev ..), mul_assoc, hc.seen.back_eq, ite_eq_right hj, mul_zero]

lemma blank_iff (hy : y.rank = 1) (M : MatFamily n E R) :
    Opens y 0 M ↔ ∀ j, y.zeroIdx ≠ j →
      (if y.down then M y.factor else (M y.factor)ᵀ) y.zeroIdx j = 0 := by
  have k := blockPred_one hy
  constructor
  · intro h j ne
    cases hd : y.down
    · simp only [hd, blockPred] at k
      exact zero_dvd_iff.mp (h (not_not.mp (mt (k j).mp (Ne.symm ne))) ((k _).mpr rfl))
    · simp only [hd, blockPred] at k
      exact zero_dvd_iff.mp (h ((k _).mpr rfl) (mt (k j).mp (Ne.symm ne)))
  · intro h e i j hi hj
    obtain rfl := y.factor_of_mixed hi hj
    rw [zero_dvd_iff]
    cases hd : y.down
    · simp only [hd, blockPred] at k
      rw [(k _).mp hj]
      rw [hd] at h
      exact h i (fun eq => (k _).mpr eq.symm hi)
    · simp only [hd, blockPred] at k
      rw [(k _).mp hi]
      rw [hd] at h
      exact h j (fun eq => hj ((k _).mpr eq.symm))

lemma clear_iff (hy : y.rank = 1) :
    Clear x y γ g a ↔ Opens y 0
      (if y.down then matrix g⁻¹ * x.rev.shrink γ * matrix a
        else matrix a⁻¹ * x.shrink γ * matrix g) := by
  rw [blank_iff hy, Clear, look_eq]
  split <;> rfl

lemma clear_both_iff (hy : y.rank = 1) :
    (Clear x y γ g a ∧ Clear x.rev y γ a g) ↔
    Opens y 0 (matrix a⁻¹ * x.shrink γ * matrix g) ∧
    Opens y 0 (matrix g⁻¹ * x.rev.shrink γ * matrix a) := by
  rw [clear_iff hy, clear_iff hy, rev_rev]
  split
  · exact and_comm
  · rfl

/-- Both opening conditions for the first half of a square. -/
def Half (x y : Step n E) (γ α : R) (g a : Gauge n E R) : Prop :=
  Opens y α (matrix a⁻¹ * x.shrink γ * matrix g) ∧
  Opens y α (matrix g⁻¹ * x.rev.shrink γ * matrix a)

lemma half_iff (hy : y.rank = 1) {α} (f : R →+* S) (ker : ∀ z, f z = 0 ↔ α ∣ z)
    (reg : IsRegular (f γ)) :
    Half x y γ α g a ↔ Clear x y (f γ) (Gauge.map f g) (Gauge.map f a) := by
  have m (M : MatFamily n E R) : Opens y α M ↔ Opens y 0 (MatFamily.map f M) := by
    simp only [Opens, ← ker, zero_dvd_iff]; rfl
  rw [Half, m, m]
  simp only [map_mul, ← Gauge.matrix_map, map_inv, Step.map_shrink]
  rw [← clear_both_iff hy]
  exact ⟨And.left, fun h => ⟨h, h.back reg⟩⟩

theorem complete_half {α} (pr : PairReg γ α) {c}
    (ha : Half x y γ α g a)
    (hc : Half y.rev x.rev α γ g⁻¹ c⁻¹) :
    ∃ b, (Square.mk g a b c).Valid x y γ α :=
  complete pr _ _ _ ha.1 (by simpa using hc.2)

private lemma row (i j : Fin n) (v : Fin n → R) (h : v j = 1) :
    ∃ M : Matrix (Fin n) (Fin n) R, M.det = 1 ∧ M i = v := by
  let I : Matrix (Fin n) (Fin n) R := 1
  have d (z : Fin n → R) (hz : z j = 1) : (I.updateRow j z).det = 1 := by
    have e : ∑ k, z k • I k = z := by ext; simp [I, Matrix.one_apply]
    rw [← e, Matrix.det_updateRow_sum, hz, Matrix.det_one, one_smul]
  by_cases hj : i = j
  · subst i; exact ⟨_, d v h, Matrix.updateRow_self⟩
  let M := I.updateRow j (v - I i)
  refine ⟨M.updateRow i (M i + M j), ?_, ?_⟩
  · rw [Matrix.det_updateRow_add_self _ hj]
    exact d _ (by simp [h, I, hj])
  simp [M, hj]

lemma det_inv_one (g : Gauge n E R) (e : E) (h : (matrix g e).det = 1) :
    (matrix g⁻¹ e).det = 1 := by
  have k := congrArg Matrix.det (congrFun (Gauge.matrix_inv_mul_matrix g) e)
  rwa [Pi.mul_apply, Matrix.det_mul, h, mul_one, Pi.one_apply, Matrix.det_one] at k

theorem probe_exists (y : Step n E) (j) (v : Fin n → R) (h : v j = 1) :
    ∃ g, probe y g = v ∧ ∀ e, (matrix g e).det = 1 := by
  obtain ⟨M, hd, hv⟩ := row y.zeroIdx j v h
  by_cases h' : y.down
  · have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (hd.symm ▸ isUnit_one)
    let g : Gauge n E R := fun _ => hu.unit
    refine ⟨g⁻¹, funext fun i => ?_, fun e => det_inv_one g e hd⟩
    rw [probe, ite_eq_left h', inv_inv]
    exact congrFun hv i
  · have ht : Mᵀ.det = 1 := (Matrix.det_transpose M).trans hd
    have hu : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (ht.symm ▸ isUnit_one)
    refine ⟨fun _ => hu.unit, funext fun i => ?_, fun _ => ht⟩
    rw [probe, ite_eq_right h']
    exact congrFun hv i

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
