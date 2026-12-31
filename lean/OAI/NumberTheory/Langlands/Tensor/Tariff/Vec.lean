module

public import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
public import OAI.NumberTheory.Langlands.Tensor.Product
public import OAI.NumberTheory.Langlands.Tensor.Power

/-!
# Vector charges as soft maxima
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Tariff

variable {K : Type} [Field K] (τ : Tariff K) {α β : Type}

theorem vecNorm_nonneg (t : α → K) : 0 ≤ τ.vecNorm t := by
  cases τ with
  | finite v => exact Real.iSup_nonneg fun _ => v.nonneg _
  | infinite => exact Real.sqrt_nonneg _

@[simp] theorem size_vec (t : α → K) : τ.size (τ.vec t) = τ.vecNorm t :=
  mass_credit τ.scale_ne (τ.vecNorm_nonneg _)

theorem vec_le_iff {t : α → K} {a} : τ.vec t ≤ a ↔ τ.vecNorm t ≤ τ.size a := by
  rw [← τ.strictMono_size.le_iff_le, size_vec]

theorem side_mass (h : 0 < τ.side) (a) : mass τ.side a = (τ.size a)^2 := by
  have hi : τ.side⁻¹ = τ.scale⁻¹ + τ.scale⁻¹ := by
    cases τ
    · exact (lt_irrefl 0 h).elim
    · simp [side, scale, div_eq_mul_inv, two_mul]
  have h' : 0 ≤ τ.scale⁻¹ := inv_nonneg.mpr τ.scale_pos.le
  simp only [size, mass, hi, coe_add_mul h' h', wexp_add, sq]

variable [Finite α] [Finite β]

theorem vec_eq (t : α → K) : τ.vec t = soft τ.side (fun i => τ.charge (t i)) := by
  cases τ with
  | finite v hv c hc =>
    let τ := Tariff.finite v hv c hc
    change τ.vec t = soft 0 (fun i => τ.charge (t i))
    apply le_antisymm
    · rw [τ.vec_le_iff]
      exact Real.iSup_le (fun i => τ.charge_le_iff.mp (le_soft 0
        (fun i => τ.charge (t i)) i)) (τ.size_nonneg _)
    · rw [soft_le_nonpos le_rfl]
      intro i
      rw [τ.charge_le_iff, τ.size_vec]
      exact le_ciSup (Set.finite_range (fun i => v (t i))).bddAbove i
  | infinite σ c hc =>
    let τ := Tariff.infinite σ c hc
    have h : 0 < τ.side := half_pos hc
    change τ.vec t = soft τ.side (fun i => τ.charge (t i))
    apply (strictMono_mass h).injective
    rw [mass_soft h]
    simp only [τ.side_mass h, τ.size_charge, τ.size_vec]
    exact Real.sq_sqrt (finsum_nonneg fun i => sq_nonneg _)

@[simp] theorem vec_eq_bot {t : α → K} : τ.vec t = ⊥ ↔ t = 0 := by
  simp [vec_eq, funext_iff]

@[simp] theorem vec_zero : τ.vec (0 : α → K) = ⊥ := τ.vec_eq_bot.mpr rfl

theorem charge_le_vec (t : α → K) (i : α) : τ.charge (t i) ≤ τ.vec t := by
  rw [τ.vec_eq]
  exact le_soft _ (fun i => τ.charge (t i)) i

theorem vec_le_nonarch (h : τ.side = 0) {t : α → K} {a} :
    τ.vec t ≤ a ↔ ∀ i, τ.charge (t i) ≤ a := by
  rw [τ.vec_eq, soft_le_nonpos h.le]

theorem vec_smul (a : K) (t : α → K) :
    τ.vec (fun i => a * t i) = τ.charge a + τ.vec t := by
  simp_rw [vec_eq, charge_mul]
  rw [soft_const_add]

theorem vec_pad {t : α → K} {u : β → K} (f : α → β) (hinj : Function.Injective f)
    (h : ∀ i, u (f i) = t i) (hu : ∀ j ∉ Set.range f, u j = 0) :
    τ.vec t = τ.vec u := by
  rw [vec_eq, vec_eq]
  exact soft_of_injective _ f hinj (fun i => by rw [h])
    (fun j hj => τ.charge_eq_bot.mpr (hu j hj))

theorem vec_equiv {t : α → K} {u : β → K} (e : α ≃ β)
    (h : ∀ i, u (e i) = t i) : τ.vec t = τ.vec u :=
  τ.vec_pad e e.injective h (fun j hj => (hj (e.surjective j)).elim)

theorem vec_single (i : α) (t : α → K) (h : ∀ j ≠ i, t j = 0) :
    τ.vec t = τ.charge (t i) := by
  calc
    _ = τ.vec (fun _ : Unit => t i) :=
      (τ.vec_pad (fun _ => i) (fun _ _ _ => Subsingleton.elim ..) (fun _ => rfl)
        (fun j hj => h j (fun e => hj ⟨(),e.symm⟩))).symm
    _ = _ := by rw [vec_eq, soft_singleton _ _ ()]

theorem vec_slices (t : α × β → K) :
    τ.vec t = soft τ.side (fun i => τ.vec (fun j => t (i,j))) := by
  simp_rw [τ.vec_eq]
  exact soft_prod ..

theorem vec_outer (t : α → K) (u : β → K) :
    τ.vec (outer t u) = τ.vec t + τ.vec u := by
  simp_rw [τ.vec_eq, outer, τ.charge_mul]
  exact soft_prod_add _ (fun i => τ.charge (t i)) (fun i => τ.charge (u i))

theorem vec_pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (t : ∀ i, α i → K) :
    τ.vec (tpi t) = ∑ i, τ.vec (t i) := by
  simp_rw [τ.vec_eq, tpi, finprod_eq_prod_of_fintype, τ.charge_prod]
  exact soft_pi τ.side_nonneg (fun i j => τ.charge (t i j))

theorem vec_pow (t : α → K) (n : ℕ) :
    τ.vec (tpow t n) = ↑n * τ.vec t := by
  simp [tpow, τ.vec_pi, nat_mul_price]

theorem charge_dot (t u : α → K) :
    τ.charge (∑ᶠ i, t i * u i) ≤ τ.vec t + τ.vec u := by
  let := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, τ.vec_eq, τ.vec_eq]
  refine (τ.charge_sum _).trans ?_
  simp_rw [τ.charge_mul]
  exact soft_subadd τ.side_nonneg τ.side_nonneg _ _

theorem vec_trivial {t : α → K} (h : t ≠ 0) : trivial.vec t = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine le_antisymm ((trivial.vec_le_nonarch rfl).mpr fun j => ?_) ?_
  · rcases eq_or_ne (t j) 0 with e | e
    · rw [e, charge_zero]; exact bot_le
    exact (charge_trivial e).le
  · exact (charge_trivial hi).ge.trans (trivial.charge_le_vec t i)

end OAI.NumberTheory.Langlands.Tensor.Tariff
