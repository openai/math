module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Arith.Gauge.Det

/-!
# Short linear combinations

Either a Gaussian integer linear form separates the target from zero and is small on the given
family, or Gaussian integer vectors admitting short linear combinations span the target.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

open Arith Module Filter Topology Bornology

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma pivot {I : Type} [Fintype I] {s : Set E} (hs : IsBounded s)
    (b : Basis I ℂ E) (hb : ∀ i, b i ∈ s) :
    ∃ a : Basis I ℂ E, (∀ i, a i ∈ s) ∧ ∀ x ∈ s, ∀ i, ‖a.repr x i‖ ≤ 2 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let D (v) := ‖b.det v‖
  have hc : Continuous D := b.continuous_toMatrix.matrix_det.norm
  let t := Set.univ.pi (fun _ : I => s)
  have ht : BddAbove (D '' t) :=
    ((IsBounded.pi (fun _ => hs)).isCompact_closure.image hc).bddAbove.mono
      (Set.image_mono subset_closure)
  have h1 : 1 ∈ D '' t := ⟨b, fun i _ => hb i, by simp [D,Basis.det_self]⟩
  have hp : 0 < sSup (D '' t) := zero_lt_one.trans_le (le_csSup ht h1)
  obtain ⟨_, ⟨v,hv,rfl⟩, hd⟩ := exists_lt_of_lt_csSup ⟨_, h1⟩ (half_lt_self hp)
  have pos := (half_pos hp).trans hd
  obtain ⟨a,rfl⟩ := Gauge.exists_basis_det b (norm_pos_iff.mp pos)
  refine ⟨a, fun i => hv i trivial, fun x hx i => ?_⟩
  have h : Function.update (⇑a) i x ∈ t := by
    intro j _
    by_cases h : j = i
    · simpa [h]
    simpa [h] using hv j trivial
  refine le_of_mul_le_mul_left ?_ pos
  refine le_trans ?_ ((le_csSup ht ⟨_,h,rfl⟩).trans (by linarith only [hd]))
  unfold D
  conv_rhs => rw [b.det.eq_smul_basis_det a]
  simp [Gauge.det_update]

lemma compress {s : Set E} (hs : IsBounded s) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ finrank ℂ E ∧
    ∃ x : J → E, (∀ j, x j ∈ s) ∧
      ∀ y ∈ s, ∃ c : J → ℂ, (∀ j, ‖c j‖ ≤ 2) ∧ ∑ j, c j • x j = y := by
  obtain ⟨u, hu, eq, hi⟩ := exists_linearIndependent ℂ s
  have := hi.finite
  let := Fintype.ofFinite u
  let V := Submodule.span ℂ (Set.range (Subtype.val : u → E))
  have hb : IsBounded ((Subtype.val : V → E) ⁻¹' s) := by
    rw [Metric.isBounded_iff] at *
    exact hs.imp fun _ h => fun _ hx _ hy => h hx hy
  obtain ⟨a,ha,bd⟩ := pivot hb (Basis.span hi)
    (fun i => by rw [Basis.span_apply]; exact hu i.property)
  refine ⟨_, _, hi.fintype_card_le_finrank, fun j => a j, ha, fun y hy => ?_⟩
  let z : V := ⟨y, by simpa [V, eq] using Submodule.subset_span (R := ℂ) hy⟩
  refine ⟨_, bd z hy, ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (a.sum_repr z)

end

lemma closed_gaussian : IsClosed (gaussian : Set ℂ) := by
  let s := Set.range (Int.cast : ℤ → ℝ)
  have h : IsClosed s := Int.isClosedEmbedding_coe_real.isClosed_range
  have e : (gaussian : Set ℂ) = Complex.re ⁻¹' s ∩ Complex.im ⁻¹' s := by
    ext z
    rw [SetLike.mem_coe, mem_gaussian]
    constructor
    · rintro ⟨a,b,rfl⟩
      exact ⟨⟨a,by simp⟩, ⟨b,by simp⟩⟩
    · rintro ⟨⟨a,ha⟩, ⟨b,hb⟩⟩
      exact ⟨a,b,by apply Complex.ext <;> simp [ha,hb]⟩
  rw [e]
  exact (h.preimage Complex.continuous_re).inter (h.preimage Complex.continuous_im)

variable {I J : Type} [Fintype I] [Fintype J]

def combo (x : J → I → ℂ) (z : J → ℂ) := ∑ j, z j • x j

open scoped Matrix Pointwise

lemma torus_exact [TransferLaws] (x : J → I → ℂ) (y : I → ℂ)
    (hy : ∀ p : I → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ j, ‖p ⬝ᵥ x j‖ ≤ 100 * ((Fintype.card I:ℝ)+1)^3) → p ⬝ᵥ y = 0) :
    ∃ z, ‖z‖ ≤ 1 ∧ ∀ i, (y - combo x z) i ∈ gaussian := by
  let s := {g : I → ℂ | ∀ i, g i ∈ gaussian}
  have hs : IsClosed s := by
    unfold s
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => closed_gaussian.preimage (continuous_apply i)
  suffices h : y ∈ combo x '' Metric.closedBall 0 1 + s by
    obtain ⟨_, ⟨z,hz,rfl⟩, g,hg,rfl⟩ := h
    exact ⟨z, by simpa using hz, by rw [add_sub_cancel_left]; exact hg⟩
  have hc : Continuous (combo x) := by unfold combo; fun_prop
  rw [← (hs.add_left_of_isCompact ((isCompact_closedBall ..).image hc)).closure_eq,
    Metric.mem_closure_iff]
  intro ε he
  let X := Matrix.of (fun i j => x j i)
  obtain ⟨z,hz,h⟩ := TransferLaws.torus X y 1 (ε/2) one_pos (half_pos he)
    (fun p hp _ hb => hy p hp fun j => (one_mul _).symm.le.trans (hb j))
  rw [show X *ᵥ z = combo x z by
    ext; simp [combo,X,Matrix.mulVec,dotProduct,mul_comm]] at h
  choose g hg hg' using h
  have hz' := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz
  refine ⟨combo x z + g, ⟨_,⟨z,by simpa,rfl⟩,g,hg,rfl⟩, ?_⟩
  rw [dist_eq_norm, ← sub_sub]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos he).le).mpr hg') (half_lt_self he)

/-- Short combination cost (ambient dimension plus one atoms,
coefficients at most two). -/
@[expose] public def Short (s : Set (I → ℂ)) (g : I → ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K), Fintype.card K ≤ Fintype.card I + 1 ∧
    ∃ (x : K → I → ℂ) (c : K → ℂ), (∀ k, x k ∈ s) ∧ (∀ k, ‖c k‖ ≤ 2) ∧
      ∑ k, c k • x k = g

lemma short_add {s : Set (I → ℂ)} {x : J → I → ℂ} {y : I → ℂ}
    (hj : Fintype.card J ≤ Fintype.card I) (hx : ∀ j, x j ∈ s) (hy : y ∈ s)
    {z z' : J → ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
    Short s (y + (combo x z - combo x z')) := by
  have hh : ‖z - z'‖ ≤ 2 :=
    (norm_sub_le ..).trans (by linarith only [hz,hz'])
  refine ⟨Option J, inferInstance, inferInstance, by simpa,
    (fun j => j.elim y x), (fun j => j.elim 1 (z-z')),
    fun | none => hy | some j => hx j,
    fun | none => by simp | some j => (norm_le_pi_norm _ j).trans hh, ?_⟩
  simp [Fintype.sum_option, sub_smul, combo, Finset.sum_sub_distrib]

public theorem dictionary [TransferLaws] {s : Set (I → ℂ)} (hs : IsBounded s)
    {y : I → ℂ} (hy : y ∈ s)
    (test : ∀ p : I → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ a ∈ s, ‖p ⬝ᵥ a‖ ≤ 200 * ((Fintype.card I:ℝ)+1)^4) →
      p ⬝ᵥ y = 0) :
    y ∈ Submodule.span ℂ {g | (∀ i, g i ∈ gaussian) ∧ Short s g} := by
  obtain ⟨J,_,hj,x,hx,rep⟩ := compress hs
  rw [finrank_fintype_fun_eq_card] at hj
  have approx (n : ℕ) := torus_exact x ((n:ℂ) • y) (by
    intro p hp h
    rw [dotProduct_smul, test p hp, smul_zero]
    intro a ha
    obtain ⟨c,hc,rfl⟩ := rep a ha
    rw [dotProduct_sum]
    refine (norm_sum_le_of_le _
      (n := fun _ => 2 * (100 * ((Fintype.card I:ℝ)+1)^3)) (fun j _ => ?_)).trans ?_
    · rw [dotProduct_smul, norm_smul]
      exact mul_le_mul (hc j) (h j) (norm_nonneg _) (by norm_num)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have le : (Fintype.card J:ℝ) ≤ Fintype.card I + 1 := by exact_mod_cast hj.step
      exact (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by ring))
  choose z hz zg using approx
  by_contra he
  obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem he
  let d (n : ℕ) := (n:ℂ) • y - combo x (z n)
  have eq (n) : f (d n) = f (d 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      refine ker (Submodule.subset_span
        ⟨fun i => gaussian.sub_mem (zg _ i) (zg _ i), ?_⟩)
      convert short_add hj hx hy (hz n) (hz (n+1)) using 1
      simp only [d, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  obtain ⟨n,hn⟩ := exists_nat_gt (((∑ j, ‖f (x j)‖) + ‖f (d 0)‖) / ‖f y‖)
  have le : (n:ℝ) * ‖f y‖ ≤ (∑ j, ‖f (x j)‖) + ‖f (d 0)‖ := by
    rw [← Complex.norm_natCast, ← norm_smul, ← map_smul, ← eq n,
      show (n:ℂ) • y = combo x (z n) + d n from (add_sub_cancel ..).symm, map_add]
    refine (norm_add_le ..).trans (add_le_add_left ?_ _)
    rw [combo,map_sum]
    refine norm_sum_le_of_le _ (fun j _ => ?_)
    rw [map_smul,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm _ _).trans (hz n))
  exact le.not_gt ((div_lt_iff₀ (norm_pos_iff.mpr hf)).mp hn)

end OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling
