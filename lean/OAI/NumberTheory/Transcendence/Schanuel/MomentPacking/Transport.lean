module

public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Bound
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.BaseChange
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ProductMaps

/-!
# Transport of moment evaluations

Up to the arithmetic depth, a 2-adic evaluation column agrees modulo powers of two with a
column of the integer sample matrix. Affine transport preserves the strict length inequality
for the restricted state.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Growth Growth.LimitState Filter Places PolyAction ArithmeticPlane Kummer DiskDiagram
open scoped Matrix Alphabet

variable {ι I J : Type} [Fintype I] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option I → K} {U : Ultrafilter ℕ}
variable (P : ApproxData J y z U) (d : ℕ)

abbrev packetMap (k : ℕ) := momentMap d (P.p k : ℤ) (P.W k)

abbrev packetColumn (k : ℕ) (σ : Arch) : Matrix (Mon J d) Unit ℤ_[2] :=
  evalColumn d ((χ σ)⁻¹ • -(P.b k σ ∘ P.pivot))

/-! ### Columns agree to arithmetic depth -/

variable {k : ℕ} {σ : Arch}

private lemma pivot_mod {u : J → ℤ} (h : σ ∈ P.packet k u)
    {n} (hn : n ≤ P.d k) (j : J) :
    PadicInt.toZModPow n ((χ σ)⁻¹ • -(P.b k σ (P.pivot j))) =
      ↑((P.p k : ℤ) * u j) := by
  have hs := P.b_shoot h (P.pivot j)
  have a : (P.W k *ᵥ u) (P.pivot j) = (P.p k : ℤ) * u j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j, P.diag]
    · exact fun i _ hi => by rw [P.offdiag _ (Ne.symm hi), zero_mul]
    · simp
  rw [a] at hs
  rw [← map_intCast (PadicInt.toZModPow n), ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [Nat.cast_ofNat]
  apply dvd_trans (pow_dvd_pow _ hn)
  rw [Units.smul_def, smul_eq_mul, mul_neg]
  exact (dvd_mul_of_dvd_right hs (-↑((χ σ)⁻¹))).trans (by
    rw [neg_mul, mul_add, Units.inv_mul_cancel_left, neg_add, sub_eq_add_neg])

theorem packetColumn_action {v : Mon J d} (h : σ ∈ P.packet k (samplePoints J d v)) {n} (hn : n ≤ P.d k) :
    ComplexDigits.pAct n (packetColumn P d k σ)ᵀ =
      ComplexDigits.iAct n ((sampleMatrix J d (P.p k)).submatrix id (fun _ : Unit => v))ᵀ := by
  rw [ComplexDigits.pAct, ComplexDigits.iAct]
  change ComplexDigits.act (((packetColumn P d k σ).map (PadicInt.toZModPow n))ᵀ) =
    ComplexDigits.act (((evalColumn d ((P.p k : ℤ) • samplePoints J d v)).map (Int.castRingHom _))ᵀ)
  rw [packetColumn, map_evalColumn, map_evalColumn]
  have e : PadicInt.toZModPow n ∘ ((χ σ)⁻¹ • -(P.b k σ ∘ P.pivot)) =
      (Int.castRingHom _) ∘ ((P.p k : ℤ) • samplePoints J d v) :=
    funext (pivot_mod P h hn)
  rw [e]

/-! ### Squares -/

variable [DecidableEq J]
open Specialization (returning)

private abbrev pivotAction (k : ℕ) (σ : Arch) (s : ℤ_[2]ˣ) :=
  momentTransport d (χ σ) s (P.b k σ ∘ P.pivot)

private theorem evalColumn_commutes (s : ℤ_[2]ˣ) (n : ℕ) (x) :
    returning n (s • 1) (ComplexDigits.iAct n (evalColumn d 0)ᵀ x) =
      ComplexDigits.pAct n (packetColumn P d k σ)ᵀ (returning n (pivotAction P d k σ s) x) := by
  rw [← ComplexDigits.pAct_cast]
  apply Specialization.returning_pAct (N := (evalColumn d 0).map (Int.castRingHom _))
  rw [packetColumn, pivotAction, momentTransport_evalColumn, map_evalColumn,
    show (Int.castRingHom ℤ_[2]) ∘ (0 : J → ℤ) = 0 from funext fun _ => map_zero _]

variable [DecidableEq I]

abbrev packetAction (k : ℕ) (σ : Arch) (s : ℤ_[2]ˣ) :=
  momentTransport d (χ σ) s (P.b k σ)

private theorem pivotAction_commutes {u : J → ℤ} (h : σ ∈ P.packet k u)
    (s : ℤ_[2]ˣ) (n : ℕ) (x) :
    returning n (pivotAction P d k σ s) (ComplexDigits.iAct n (packetMap P d k)ᵀ x) =
      ComplexDigits.iAct n (packetMap P d k)ᵀ (returning n (packetAction P d k σ s) x) := by
  apply Specialization.returning_iAct (M := packetMap P d k) (N := packetMap P d k)
  change _ * (packetMap P d k).map (Int.castRingHom ℤ_[2]) =
    (packetMap P d k).map (Int.castRingHom ℤ_[2]) * _
  rw [packetMap, map_momentMap]
  simp only [Int.coe_castRingHom, Int.cast_natCast]
  apply momentTransport_momentMap d _ _ _ _ _ _ _ PadicInt.Coe.ringHom
    (fun _ _ he => Subtype.ext he) (Nat.cast_ne_zero.mpr (P.pos k).ne')
  exact funext fun i => (P.b_linear h i).symm

section

variable [StateSpace.Facts] {B : ScaledFamily ι}

abbrev restrictedState (r n : ι → ℕ)
    (x : LimitState B (fun i => ComplexDigits (n i) (Mon (Option I) d))) :
    LimitState B (fun i => ComplexDigits (n i) (Mon J d)) :=
  forward (fun i a => ComplexDigits.iAct _ (packetMap P d (r i))ᵀ a) 1 x

theorem gap_restrictedState {r n : ι → ℕ} {v : Mon J d} {σ : ι → Arch}
    (mem : ∀ᶠ i in B.U, σ i ∈ P.packet (r i) (samplePoints J d v))
    (s : ι → ℤ_[2]ˣ)
    (x : LimitState B (fun i => ComplexDigits (n i) (Mon (Option I) d)))
    (gap : let y := restrictedState P d r n x
           length y < Fintype.card (Mon J d) *
             length (forward (fun i a => ComplexDigits.iAct (n i) (evalColumn d 0)ᵀ a) 1 y)) :
    let z := restrictedState P d r n (relabel
      (fun i => (returning _ (packetAction P d (r i) (σ i) (s i))).toEquiv) x)
    length z < Fintype.card (Mon J d) *
      length (forward (fun i a => ComplexDigits.pAct (n i) (packetColumn P d (r i) (σ i))ᵀ a) 1 z) := by
  dsimp only [restrictedState]
  have h := forward_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (packetMap P d (r i))ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (mem.mono fun i hi => pivotAction_commutes P d hi (s i) (n i))) 1 x

  rw [h, length_relabel (.addEquiv _)]
  have h' := forward_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (evalColumn d 0)ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (.of_forall fun i =>
      evalColumn_commutes P d (k := r i) (σ := σ i) (s i) (n i))) 1 (restrictedState P d r n x)
  dsimp only [restrictedState] at h'
  rw [h', length_relabel (.addEquiv _)]
  exact gap

end
/-! ### Rates -/

section

open MovingFlags

variable {V : Type} {R : DiagramScale ι V} {b : ℕ → ℕ} (B : Bandwidth R b)
variable (ht : Tendsto R.k R.U U)
variable (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)

include B hw in
omit [DecidableEq J] [DecidableEq I] in
theorem depth_rate :
    ∃ m : ℕ, ∀ᶠ i in R.U, b (R.k i) ≤ 2 ^ m * P.d (R.k i) := by
  obtain ⟨C,hC⟩ := B
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((|C| * Real.log 2) / P.η)
    (by norm_num : (1:ℝ)<2)
  have hm' : |C| * Real.log 2 ≤ (2:ℝ)^m * P.η :=
    (div_le_iff₀ P.margin.1).mp hm.le
  use m
  filter_upwards [hC, hw] with i hi hw
  have hk : 1 < (P.k (R.k i) : ℝ) := by exact_mod_cast P.k_large (R.k i)
  have hd := Real.log_le_log (by positivity) (P.depth (R.k i)).1
  rw [Real.log_rpow (by positivity), Real.log_pow] at hd
  rw [hw, ← div_eq_inv_mul, div_le_iff₀ (Real.log_pos hk)] at hi

  have : (b (R.k i) : ℝ) ≤ 2 ^ m * P.d (R.k i) := by
    apply (mul_le_mul_iff_left₀ P.margin.1).mp
    calc
      _ ≤ |C| * Real.log (P.k (R.k i)) * P.η := by
        gcongr
        · exact P.margin.1.le
        · exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_pos hk).le)
      _ = |C| * (P.η * Real.log (P.k (R.k i))) := by ring
      _ ≤ |C| * (P.d (R.k i) * Real.log 2) := by gcongr
      _ = |C| * Real.log 2 * P.d (R.k i) := by ring
      _ ≤ (2 ^ m * P.η) * P.d (R.k i) := by gcongr
      _ = _ := by ring
  exact_mod_cast this

include ht hw in
omit [DecidableEq I] in
theorem sampleMatrix_rate :
    ∃ r : LogScale R.U, (∀ᶠ i in R.U, R.weight i * r.height i = 1) ∧
      r.Sub (seqGerm R.U (fun i => (sampleMatrix J d (P.p (R.k i))).det)) := by
  let f : JetBound.Focus P R.U := ⟨R.k, ht⟩
  let k : LogScale R.U :=
    ⟨fun i => P.k (R.k i), tendsto_natCast_atTop_atTop.comp (P.k_grows.comp ht)⟩
  refine ⟨k.log, ?_, sampleMatrix_det_sub J d (f.p_small (k := k) (fun _ => rfl))⟩
  filter_upwards [hw, k.log.grows.eventually (eventually_gt_atTop 0)] with i h h'
  rw [h]
  exact inv_mul_cancel₀ h'.ne'

end
end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking
