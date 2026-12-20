module

public import OAI.NumberTheory.ShaFiniteness.FS.Branch
public import OAI.NumberTheory.ShaFiniteness.Op.Power
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace

/-!
# Branch algebra and place counting
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Script
open OAI.NumberTheory.RankCircuits Classical

variable (D : Script)

theorem card_br : (Fintype.card D.Br : ℝ) = D.g := by
  unfold Br g
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem card_finEmb (q : Nat.Primes) : (Fintype.card (FinEmb D.K q) : ℝ) = D.g := by
  unfold FinEmb g
  rw [NumberField.Embeddings.card]

theorem sum_wt (q : Nat.Primes) : ∑ u : FinEmb D.K q, D.wt ⟨q,u⟩ = 1 := by
  simp [wt, card_finEmb, D.g_pos.ne']

variable {q : Nat.Primes}

def here (u : FinPlace D.K) (σ : D.Br) : AllVPlace D.K :=
  ⟨u.1, VPlace.mk (D.emb u.2 σ)⟩

theorem emb_bijective (σ : D.Br) :
    Function.Bijective (fun u : FinEmb D.K q => D.emb u σ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun u => D.emb u σ⁻¹, ?_, ?_⟩
  · intro u; ext x
    change u (σ (σ.symm x)) = u x
    rw [AlgEquiv.apply_symm_apply]
  · intro u; ext x
    change u (σ.symm (σ x)) = u x
    rw [AlgEquiv.symm_apply_apply]


theorem sum_emb (σ : D.Br) (f : VPlace D.K q → ℝ) :
    ∑ u : FinEmb D.K q, D.wt ⟨q,u⟩ * f (VPlace.mk (D.emb u σ)) = ∑ v, v.weight * f v := by
  rw [VPlace.sum_weight_mul, D.card_finEmb, div_eq_inv_mul]
  unfold wt
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective _ (D.emb_bijective σ)) (fun u => f (VPlace.mk u))

theorem sum_here (σ : D.Br) (v : AllVPlace D.K) (c : ℝ) :
    ∑ u : FinEmb D.K v.1, D.wt ⟨_,u⟩ * (if D.here ⟨_,u⟩ σ = v then c else 0) =
      v.2.weight * c := by
  rcases v with ⟨q,v⟩
  simpa [here] using D.sum_emb σ (fun v' => if v' = v then c else 0)

theorem proj_apply (s : Set D.Br) (σ : D.Br) : D.proj s σ = if σ ∈ s then 1 else 0 := rfl

theorem single_apply (σ : D.Br) (T) (τ) : D.single σ T τ = if τ = σ then T else 0 := by
  simp [single, proj_apply]

theorem proj_commute (s) (T : D.Bop) : Commute (D.proj s) T := by
  unfold Commute SemiconjBy
  funext σ
  by_cases h : σ ∈ s <;> simp [proj_apply,h]

@[simp] theorem proj_empty : D.proj ∅ = 0 := funext fun _ => by simp [proj_apply]

@[simp] theorem proj_univ : D.proj Set.univ = 1 := funext fun _ => by simp [proj_apply]


theorem proj_mul (s t) : D.proj s * D.proj t = D.proj (s ∩ t) := by
  funext σ; by_cases h : σ ∈ s <;> simp [proj_apply,h]

@[simp] theorem proj_sq (s) : D.proj s * D.proj s = D.proj s := by simp [proj_mul]

theorem proj_mul_singleton (s) (σ) :
    D.proj s * D.proj {σ} = if σ ∈ s then D.proj {σ} else 0 := by
  funext τ
  split_ifs <;> by_cases h : τ = σ <;> simp_all [proj_apply]

theorem proj_mul_bop (σ) (T : D.Bop) :
    D.proj {σ} * T = D.proj {σ} * D.lift (T σ) := by
  funext τ; by_cases h : τ = σ <;> simp [proj_apply,h]

theorem sum_proj : ∑ σ, D.proj {σ} = 1 := by
  funext τ; simp [proj_apply]

theorem sum_single (T : D.Bop) : ∑ σ, D.single σ (T σ) = T := by
  funext τ; simp [single_apply]

@[simp] theorem single_one (σ) : D.single σ 1 = D.proj {σ} := by simp [single]

theorem single_add (σ) (T U) : D.single σ (T+U) = D.single σ T + D.single σ U := by
  simp [single,mul_add]

theorem single_mul (σ) (T U) : D.single σ (T*U) = D.single σ T * D.single σ U := by
  funext τ; by_cases h : τ = σ <;> simp [single_apply,h]


theorem rat_pow (q d) : (D.pow q d).Rat D.n := Op.rat_qpow ..

theorem good_pow (q) {d} (hd : 0 ≤ d) : (D.pow q d).Good D.n := Op.good_qpow _ _ hd

theorem cost_pow (q) {d} (hd : 0 ≤ d) : (D.pow q d).cost D.n = d := Op.cost_qpow _ _ hd

theorem scalar_pow (q d) : (D.pow q d).Scalar := Op.scalar_qpow ..

theorem pow_add (q d e) : D.pow q (d+e) = D.pow q d * D.pow q e := Op.qpow_add ..

theorem pow_zero (q) : D.pow q 0 = 1 := Op.qpow_zero ..

theorem Bop.Good.rat {D : Script} {T : D.Bop} (h : T.Good) : T.Rat := fun σ => (h σ).rat

theorem Bop.Good.integralAt {D : Script} {T : D.Bop} (h : T.Good) (u : FinEmb D.K q) :
    T.IntegralAt u := fun σ => (h σ).integralAt _

theorem Bop.Scalar.commute {D : Script} {T : D.Bop} (h : T.Scalar) (U : D.Bop) :
    Commute T U := funext fun σ => ((h σ).commute _).eq

theorem rat_one : (1 : D.Bop).Rat := fun _ => Op.rat_one

theorem rat_zero : (0 : D.Bop).Rat := fun _ => Op.rat_zero

theorem good_proj (s) : (D.proj s).Good := by
  intro σ
  rw [proj_apply]; split
  · exact Op.good_one
  · exact Op.good_zero

theorem rat_proj (s) : (D.proj s).Rat := (D.good_proj s).rat


namespace Bop
variable {D} {T U : D.Bop}

theorem Rat.add (h : T.Rat) (k : U.Rat) : (T+U).Rat := fun σ => (h σ).add (k σ)
theorem Rat.mul (h : T.Rat) (k : U.Rat) : (T*U).Rat := fun σ => (h σ).mul (k σ)
theorem Rat.neg (h : T.Rat) : (-T).Rat := fun σ => (h σ).neg
theorem Rat.sub (h : T.Rat) (k : U.Rat) : (T-U).Rat := fun σ => (h σ).sub (k σ)

theorem Rat.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, (f i).Rat) : (∑ i ∈ s, f i).Rat := by
  induction s using Finset.induction_on with
  | empty => simpa using D.rat_zero
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Bop

theorem rat_lift {T : D.R} (h : T.Rat D.n) : (D.lift T).Rat := fun _ => h

theorem good_lift {T : D.R} (h : T.Good D.n) : (D.lift T).Good := fun _ => h

theorem scalar_lift {T : D.R} (h : T.Scalar) : (D.lift T).Scalar := fun _ => h

theorem blockConst_lift (T : D.R) (u : FinEmb D.K q) : (D.lift T).BlockConst u :=
  fun _ _ _ => rfl

theorem rat_single (σ) {T : D.R} (h : T.Rat D.n) : (D.single σ T).Rat :=
  (D.rat_proj _).mul (D.rat_lift h)

end OAI.NumberTheory.ShaFiniteness.Script
