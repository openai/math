module

public import OAI.NumberTheory.Langlands.Tensor.SoftBasic

/-! # Soft maximum calculus -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {ι κ : Type*} {w : ℝ}
variable [Finite ι] [Finite κ]

theorem soft_eq_of_max (hw : w ≤ 0) (f : ι → WithBot ℝ) (i : ι)
    (h : ∀ j, f j ≤ f i) : soft w f = f i :=
  le_antisymm ((soft_le_nonpos hw).mpr h) (le_soft ..)

theorem soft_equiv {f : ι → WithBot ℝ} {g : κ → WithBot ℝ}
    (e : ι ≃ κ) (h : ∀ i, f i = g (e i)) :
    soft w f = soft w g := by
  rcases le_or_gt w 0 with hw | hw
  · simp_rw [soft_nonpos hw, h]
    exact e.iSup_comp
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply (strictMono_mass hw).injective
  simp only [mass_soft hw, finsum_eq_sum_of_fintype, h]
  exact e.sum_comp (fun i => mass w (g i))

theorem soft_sigma {κ : ι → Type*} [∀ i, Finite (κ i)]
    (w : ℝ) (f : ∀ i, κ i → WithBot ℝ) :
    soft w (fun p : Σ i, κ i => f p.1 p.2) = soft w (fun i => soft w (f i)) := by
  rcases le_or_gt w 0 with hw | hw
  · apply le_antisymm
    · exact (soft_le_nonpos hw).mpr fun p => (le_soft ..).trans
        (le_soft w (fun i => soft w (f i)) p.1)
    · exact (soft_le_nonpos hw).mpr fun i => (soft_le_nonpos hw).mpr fun j =>
        le_soft w (fun p : Σ i, κ i => f p.1 p.2) ⟨i,j⟩
  apply (strictMono_mass hw).injective
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (κ i)
  simp only [mass_soft hw, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma ..

theorem soft_add (w : ℝ) (f : ι → WithBot ℝ) (a : WithBot ℝ) :
    soft w (fun i => f i + a) = soft w f + a := by
  let := Fintype.ofFinite ι
  rcases le_or_gt w 0 with hw | hw
  · cases isEmpty_or_nonempty ι
    · simp [soft_nonpos hw]
    · obtain ⟨i,hi⟩ := Finite.exists_max f
      rw [soft_eq_of_max hw f i hi,
        soft_eq_of_max hw _ i (fun j => add_le_add_left (hi j) a)]
  apply (strictMono_mass hw).injective
  simp only [mass_add, mass_soft hw, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_mul]

theorem soft_const_add (w : ℝ) (f : ι → WithBot ℝ) (a : WithBot ℝ) :
    soft w (fun i => a + f i) = a + soft w f := by
  simpa only [add_comm a] using soft_add w f a

theorem soft_empty [IsEmpty ι] (w : ℝ) (f : ι → WithBot ℝ) : soft w f = ⊥ :=
  soft_eq_bot.mpr fun i => isEmptyElim i

theorem soft_const [Nonempty ι] (hw : 0 ≤ w) (a : WithBot ℝ) :
    soft w (fun _ : ι => a) = a + ↑(w * Real.log (Nat.card ι)) := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [soft_eq_of_max le_rfl _ (Classical.arbitrary _) (fun _ => le_rfl)]
    simp
  have hn : 0 < (Nat.card ι : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply (strictMono_mass hw).injective
  let := Fintype.ofFinite ι
  rw [mass_soft hw, mass_add, WithBot.coe_mul, ← wlog_pos_arg hn,
    mass_credit hw.ne' hn.le, finsum_eq_sum_of_fintype]
  simp [Nat.card_eq_fintype_card, mul_comm]

theorem soft_le (hw : 0 ≤ w) {f : ι → WithBot ℝ} {a : WithBot ℝ} (h : ∀ i, f i ≤ a) :
    soft w f ≤ a + ↑(w * Real.log (Nat.card ι)) := by
  cases isEmpty_or_nonempty ι
  · rw [soft_empty]; exact bot_le
  rw [← soft_const hw]
  exact soft_mono h

theorem soft_exists [Nonempty ι] (hw : 0 ≤ w) (f : ι → WithBot ℝ) :
    ∃ i, soft w f ≤ f i + ↑(w * Real.log (Nat.card ι)) := by
  obtain ⟨i, hi⟩ := Finite.exists_max f
  exact ⟨i, soft_le hw hi⟩

theorem soft_singleton [Subsingleton ι] (w : ℝ) (f : ι → WithBot ℝ) (i : ι) :
    soft w f = f i := by
  rcases le_total w 0 with hw | hw
  · exact soft_eq_of_max hw _ i (fun j => le_of_eq (congrArg f (Subsingleton.elim ..)))
  have : Nonempty ι := ⟨i⟩
  have : f = fun _ => f i := funext fun _ => congrArg f (Subsingleton.elim ..)
  conv_lhs => rw [this, soft_const hw]
  simp [Nat.card_unique]

theorem soft_group (w : ℝ) (f : ι → WithBot ℝ) (g : ι → κ) :
    soft w f = soft w (fun j => soft w (fun i : {i // g i = j} => f i)) := by
  rw [← soft_sigma]
  symm
  exact soft_equiv (Equiv.sigmaFiberEquiv g) (fun _ => rfl)

theorem soft_mono_of_injective (w : ℝ) {f : ι → WithBot ℝ} {g : κ → WithBot ℝ}
    (e : ι → κ) (he : Function.Injective e) (h : ∀ i, f i ≤ g (e i)) :
    soft w f ≤ soft w g := by
  rw [soft_group w f e]
  apply soft_mono
  intro j
  have : Subsingleton {i // e i = j} :=
    ⟨fun a b => Subtype.ext (he (a.property.trans b.property.symm))⟩
  rcases isEmpty_or_nonempty {i // e i = j} with _ | ⟨⟨a⟩⟩
  · rw [soft_empty]; exact bot_le
  · rw [soft_singleton _ _ a]
    exact (h a).trans_eq (congrArg g a.property)

theorem soft_of_injective (w : ℝ) {f : ι → WithBot ℝ} {g : κ → WithBot ℝ}
    (e : ι → κ) (he : Function.Injective e) (h : ∀ i, f i = g (e i))
    (k : ∀ j ∉ Set.range e, g j = ⊥) :
    soft w f = soft w g := by
  apply le_antisymm (soft_mono_of_injective w e he (fun i => (h i).le))
  rw [soft_group w f e]
  apply soft_mono
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [← h]
    exact le_soft _ (fun i : {j // e j = e i} => f i) ⟨i,rfl⟩
  · rw [k _ hj]
    exact bot_le

theorem soft_prod (w : ℝ) (f : ι × κ → WithBot ℝ) :
    soft w f = soft w (fun i => soft w (fun j => f (i,j))) := by
  rw [← soft_sigma]
  symm
  exact soft_equiv (Equiv.sigmaEquivProd ι κ) (fun _ => rfl)

theorem soft_prod_add (w : ℝ) (f : ι → WithBot ℝ) (g : κ → WithBot ℝ) :
    soft w (fun p : ι × κ => f p.1 + g p.2) = soft w f + soft w g := by
  rw [soft_prod]
  simp_rw [soft_const_add]
  rw [soft_add]

theorem soft_scale {c : ℝ} (hc : 0 < c) (w : ℝ) (f : ι → WithBot ℝ) :
    soft (c*w) (fun i => ↑c * f i) = ↑c * soft w f := by
  rcases le_or_gt w 0 with hw | hw
  · cases isEmpty_or_nonempty ι
    · rw [soft_empty, soft_empty, coe_mul_bot hc.ne']
    obtain ⟨i,hi⟩ := Finite.exists_max f
    rw [soft_eq_of_max hw f i hi,
      soft_eq_of_max (mul_nonpos_of_nonneg_of_nonpos hc.le hw) _ i
        (fun j => mul_le_mul_of_nonneg_left (hi j) (WithBot.coe_le_coe.mpr hc.le))]
  simp [soft_pos (mul_pos hc hw), soft_pos hw, mass, mul_assoc, inv_mul_price hc.ne']

end OAI.NumberTheory.Langlands.Tensor
