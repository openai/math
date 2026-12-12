module

public import OAI.NumberTheory.Vojta.Geometry.Arc.HigherCoefficients
public import OAI.NumberTheory.Vojta.Geometry.Arc.UniversalJet
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Building arc tests

Any distribution with adapted local frames gives arc tests of every
length and hence pseudo-effectivity of the determinant.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open HeightFiltration Jet PowerSeries
open MvPolynomial (aeval)
local notation "C'" => MvPolynomial.C

variable {r : ℕ} [CharZero F]

section Integral

variable (N : ℕ) (E : Fin r → Derivation k F F) (O : ValuationSubring F)

omit [CharZero F] in
private lemma slot_mul_bound (i : Fin (r + 1)) (a : F) (g : (Poly N (r + 1) F)⟦X⟧) (n : ℕ)
    (h : ∀ m ≤ n, ∀ d, (coeff m g).coeff d / a ∈ O) (d) :
    (coeff n (slot F N i * g)).coeff d / a ∈ O := by
  rw [coeff_mul, MvPolynomial.coeff_sum, Finset.sum_div]
  refine sum_mem fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [slot, coeff_mk]
  split
  · rw [MvPolynomial.coeff_X_mul']
    split
    · exact h _ (by omega) _
    · rw [zero_div]; exact zero_mem _
  · rw [zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_div]; exact zero_mem _

-- If a principal module aO is stable under the distribution derivations,
-- it is also stable coefficient-by-coefficient under universal jets.
private lemma integral (hk : ∀ x : k, algebraMap k F x ∈ O)
    (hE : ∀ i z, z ∈ O → E i z ∈ O)
    (a : F) (ha : a ≠ 0) (hla : ∀ i, E i a / a ∈ O)
    (z : F) (hz : z / a ∈ O) (n : ℕ) (d) :
    (coeff n (traj N E z)).coeff d / a ∈ O := by
  have stable (i) (x : F) (hx : x / a ∈ O) : E i x / a ∈ O := by
    rw [← mul_div_cancel₀ x ha]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_left₀ _ ha,
      mul_div_assoc]
    exact add_mem (hE _ _ hx) (mul_mem hx (hla i))
  have run (n : ℕ) (x : F) (hx : x / a ∈ O) (e) :
      (coeff n (Flow.run E (input F N) x)).coeff e / a ∈ O := by
    induction n using Nat.strongRecOn generalizing x e with
    | ind n ih =>
      cases n with
      | zero =>
        rw [Flow.start, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
        split
        · exact hx
        · rw [zero_div]; exact zero_mem _
      | succ n =>
        rw [Flow.step, MvPolynomial.algebraMap_eq, mul_comm _ (C' _),
          MvPolynomial.coeff_C_mul, mul_div_assoc, MvPolynomial.coeff_sum, Finset.sum_div]
        refine mul_mem ?_ (sum_mem fun i _ => slot_mul_bound N O i.succ a _ _ (fun m hm =>
          ih m (by omega) _ (stable i x hx)) _)
        simpa using hk (((n : k) + 1)⁻¹)
  cases n with
  | zero =>
    rw [traj_zero]
    simpa only [Flow.start, MvPolynomial.algebraMap_eq] using run 0 z hz d
  | succ n =>
    rw [traj_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_div]
    exact add_mem (run _ _ hz d) (slot_mul_bound _ _ _ _ _ _ (fun m _ => run m z hz) d)

end Integral

section Exclude

variable (N : ℕ) (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
variable {K : Type} [Field K] [Algebra F K]

include hD

-- The coordinate-series coefficients generate the full polynomial
-- algebra of jets. At each level, solve for the scales and then
-- recover the inputs using independence on field generators.

private lemma detect (c : Fin r → F)
    (h : ∀ i, ∑ j, c j * D j (S.x i) = 0)
    (j) : c j = 0 := by
  apply Fintype.linearIndependent_iff.mp hD c _ j
  ext z
  have hm : z ∈ IntermediateField.adjoin k (Set.range S.x) := by rw [S.gen]; trivial
  rw [Derivation.zero_apply]
  refine OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (s := Set.range S.x) (isAlgebraic_algebraMap (A := F)
      (⟨z, hm⟩ : IntermediateField.adjoin k (Set.range S.x))) ?_
  rintro _ ⟨i, rfl⟩
  rw [deriv_sum_apply]
  simpa only [Derivation.smul_apply, smul_eq_mul] using h i

private lemma generates (A : Subalgebra F (Poly N (r + 1) F))
    (h : ∀ i n, n ≤ N → coeff n (traj N D (S.x i)) ∈ A) (a) :
    MvPolynomial.X a ∈ A := by
  have hs (n : ℕ) (hn : n < N) : coeff n (slot F N (r := r) 0) ∈ A := by
    have e := h S.one (n+1) hn
    rw [S.x_one, traj, map_one, mul_one, scale_succ _ _ hn] at e
    rwa [slot_coeff _ _ _ hn]
  have inp (n : ℕ) : n < N → ∀ j : Fin r, coeff n (input F N j) ∈ A := by
    induction n using Nat.strongRecOn with | ind n ih =>
    intro hn j
    -- Lower inputs give the flow to order n
    have flow (m : ℕ) : m ≤ n → ∀ z, coeff m (Flow.run D (input F N) z) ∈ A := by
      induction m using Nat.strongRecOn with | ind m ih' =>
      intro hm z
      cases m with
      | zero => rw [Flow.start]; exact A.algebraMap_mem _
      | succ m =>
        rw [Flow.step]
        refine mul_mem (sum_mem fun j _ => ?_) (A.algebraMap_mem _)
        rw [coeff_mul]
        refine sum_mem fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        exact mul_mem (ih _ (by omega) (by omega) j) (ih' _ (by omega) (by omega) _)
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A.toSubmodule _).mp
    intro L hL
    rw [Submodule.mem_dualAnnihilator] at hL
    apply S.detect D hD (fun j => L (coeff n (input F N j))) _ j
    intro i
    -- Top flow coefficient on xᵢ is also in A (from trajectory)
    have e : coeff (n+1) (Flow.run D (input F N) (S.x i)) ∈ A := by
      have ht := h i (n+1) hn
      rw [traj_succ, coeff_mul] at ht
      refine (add_mem_cancel_right ?_).mp ht
      refine sum_mem fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      exact mul_mem (hs _ (by omega)) (flow _ (by omega) _)
    have d : L (coeff n (d⁄dX (Flow.run D (input F N) (S.x i)))) = 0 := by
      rw [coeff_derivative]
      exact hL _ (A.mul_mem e (add_mem (natCast_mem _ _) (one_mem _)))
    rw [Flow.deriv, map_sum, map_sum] at d
    rw [← d]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul, map_sum, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
    · dsimp
      rw [Flow.start, mul_comm, mul_comm _ (algebraMap F _ _), ← Algebra.smul_def,
        L.map_smul, smul_eq_mul]
    · rintro ⟨a, b⟩ hm hne
      simp only [Finset.mem_antidiagonal] at hm
      have : a < n := by
        by_contra! hb
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact hL _ (A.mul_mem (ih a this (by omega) j) (flow b (by omega) _))
  obtain ⟨n, i⟩ := a
  rw [← slot_coeff F N i n.isLt]
  induction i using Fin.cases with
  | zero => exact hs _ n.isLt
  | succ j => exact inp _ n.isLt j

-- Thus by the barrier, high coefficients yield the required root test.
private lemma root {L : ℕ} (hb : S.Barrier L)
    [IsAlgClosed K] (x : Fin N × Fin (r + 1) → K) (hx : x ≠ 0)
    (high : ∀ i n, n ≤ N → N < L * n → aeval x (coeff n (traj N D (S.x i))) = 0) :
    ∃ a : K, ∀ i ∈ S.B, ∑ n ∈ Finset.range (N + 1),
      aeval x (coeff n (traj N D (S.x i))) * a ^ n = 0 := by
  let := charZero_of_injective_algebraMap (algebraMap F K).injective
  let := Algebra.compHom K (algebraMap k F)
  let : IsScalarTower k F K := .of_algebraMap_eq (fun _ => rfl)
  let φ := (aeval (R := F) x).toRingHom
  let u j := map φ (input F N j)
  let s := map φ (scale F N r)
  have hs : coeff 0 s = 1 := by rw [coeff_map, scale_zero, map_one]
  let H : F →ₐ[k] K⟦X⟧ :=
    { Flow.run D u with
      commutes' := fun a => by
        change Flow.run D u _ = _
        rw [Flow.base, PowerSeries.algebraMap_apply]; rfl }
  have start z : constantCoeff (H z) = algebraMap F K z := by
    rw [← coeff_zero_eq_constantCoeff]
    exact Flow.start ..
  have map_traj z n :
      aeval x (coeff n (traj N D z)) = coeff n (s * H z) := by
    change φ _ = _
    rw [← coeff_map, traj, map_mul, Flow.map_run]; rfl
  simp only [map_traj] at high ⊢
  rcases hb K H start s (by rwa [← coeff_zero_eq_constantCoeff]) N high with h | h
  · -- Trajectories were constant, so x is the zero specialization
    apply (hx _).elim
    funext a
    rw [← MvPolynomial.aeval_X (R := F) x,
      ← MvPolynomial.aeval_X (R := F) (0 : Fin N × Fin (r + 1) → K) a]
    refine S.generates N D hD (AlgHom.equalizer (aeval x) (aeval 0)) (fun i n hn => ?_) a
    rw [AlgHom.mem_equalizer]
    cases n with
    | zero => rw [traj_zero, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    | succ n =>
      rw [map_traj, h i _ (Nat.succ_pos _) hn, MvPolynomial.aeval_zero,
        MvPolynomial.constantCoeff_eq]
      have hc : (coeff (n+1) (traj N D (S.x i))).coeff 0 = 0 := by
        by_contra he
        simpa using traj_hom N D _ _ he
      rw [hc, map_zero]
  · exact h

end Exclude

/-- Integral relative to the local log frame. -/
@[expose]
def Regular (v : α) (d : Derivation k F F) : Prop :=
  ∀ i, (S.e v).repr d i ∈ S.O v

omit [CharZero F] in
private lemma preserves (v : α) (hv : S.good v) (d : Derivation k F F)
    (hd : S.Regular v d) (z : F) (hz : z ∈ S.O v) :
    d z ∈ S.O v := by
  rw [← (S.e v).sum_repr d, deriv_sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hd i) (S.good_mem v hv i z hz)

omit [CharZero F] in
private lemma log_boundary (v : α) (hv : S.good v) (d : Derivation k F F)
    (hd : S.Regular v d) :
    d (S.x (S.q v) / S.x (S.p v)) / (S.x (S.q v) / S.x (S.p v)) ∈ S.O v := by
  rw [← (S.e v).sum_repr d, deriv_sum_apply, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
  exact mul_mem (hd i) (S.good_boundary v hv i)

abbrev V := {v // S.good v}
abbrev O' (v : S.V) := S.O v.val

/-- Arc test from jets of the distribution with frame D.
We use locally regular frames E with triangular transition from D. -/
lemma test {L : ℕ} (hb : S.Barrier L)
    (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
    (E : S.V → Fin r → Derivation k F F)
    (hE : ∀ v i, S.Regular v.val (E v i))
    (b : S.V → Fin r → Fin r → F)
    (htri : ∀ v i j, j < i → b v i j = 0)
    (htrans : ∀ v j, E v j = ∑ i, b v i j • D i)
    (H : S.V → F) (hH : ∀ v, H v * S.x (S.p v.val) ∈ S.O' v)
    (N : ℕ) :
    Nonempty (Test S.O' H N (r + 1) L
      (fun v => Fin.cons 1 (fun i => b v i i))) := by
  have ht v j z : E v j z = ∑ i, b v i j * D i z := by
    rw [htrans, deriv_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
  have hp (v : S.V) := S.xp_ne v.val
  refine ⟨{
    images := fun v => image N (E v) (b v) (S.x (S.p v.val))
    images_hom := fun _ _ => image_hom ..
    images_tri := fun v => image_tri _ _ _ _ (htri v)
    images_diag := fun v => image_diag _ _ _ _ (hp v)
    ι := ι
    boundary := S.B
    coords := fun i n => coeff n (traj N D (S.x i))
    coords_hom := fun _ _ _ => traj_hom ..
    generates := S.generates N D hD
    coords_cost := ?_
    coords_local := ?_
    arc := fun _ _ _ _ => S.root N D hD hb
  }⟩
  · intro i n hn v d
    rw [transport _ _ _ _ (hp v) _ (ht v) _ _ hn, MvPolynomial.coeff_C_mul, ← mul_assoc]
    apply mul_mem (hH v)
    rw [← div_one (AddMonoidAlgebra.coeff _ d)]
    refine integral N (E v) _ (S.base_mem v.val)
      (fun j => S.preserves _ v.property _ (hE v j)) 1 one_ne_zero ?_ _ ?_ n d
    · simp
    · rw [div_one]
      exact S.xp_pivot v.val i
  · intro v
    refine ⟨S.q v.val, S.q_mem _, _, S.xq_ne _, traj_zero .., fun n hn d => ?_⟩
    rw [transport _ _ _ _ (hp v) _ (ht v) _ _ hn, MvPolynomial.coeff_C_mul,
      mul_comm, ← div_div_eq_mul_div]
    have hnz := div_ne_zero (S.xq_ne v.val) (hp v)
    exact integral N (E v) _ (S.base_mem v.val)
      (fun j => S.preserves _ v.property _ (hE v j)) _ hnz
      (fun j => S.log_boundary _ v.property _ (hE v j)) _
      (by rw [div_self hnz]; exact one_mem _) n d

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
