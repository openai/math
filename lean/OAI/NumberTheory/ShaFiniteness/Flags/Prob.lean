module

public import OAI.NumberTheory.ShaFiniteness.Flags.GateTools
public import Mathlib.Algebra.BigOperators.Field

/-!
# Bit probability

All predicates are assigned probabilities finitely additively and invariant
under every gate. In particular, every register is uniform and independent
of any predicate on remaining bits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Function Filter Topology

variable {α β : Type*}

section Frac

lemma frac_congr {p q : α → Prop} (h : ∀ x, p x ↔ q x) : frac p = frac q :=
  congrArg frac (funext fun x => propext (h x))

lemma frac_equiv (e : α ≃ β) (p : β → Prop) : frac (fun x => p (e x)) = frac p := by
  unfold frac
  rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv (q := p) fun _ => Iff.rfl)]

lemma frac_nonneg (p : α → Prop) : 0 ≤ frac p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] lemma frac_false : frac (fun _ : α => False) = 0 := by simp [frac]

lemma frac_card [Fintype α] (p : α → Prop) [DecidablePred p] :
    frac p = (Finset.univ.filter p).card / (Fintype.card α : ℝ) := by
  simp [frac, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma frac_sum [Fintype α] (p : α → Prop) [DecidablePred p] :
    frac p = ∑ x, (if p x then 1 else 0) / (Nat.card α : ℝ) := by
  rw [frac_card, ← Finset.sum_div, Finset.sum_boole, Nat.card_eq_fintype_card]

variable [Finite α]

lemma frac_mono {p q : α → Prop} (h : ∀ x, p x → q x) : frac p ≤ frac q := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (Set.inclusion h) (Set.inclusion_injective _))) (Nat.cast_nonneg _)

@[simp] lemma frac_true [Nonempty α] : frac (fun _ : α => True) = 1 := by
  classical
  let := Fintype.ofFinite α
  simp [frac_card, Fintype.card_ne_zero]

lemma frac_le_one [Nonempty α] (p : α → Prop) : frac p ≤ 1 :=
  (frac_mono (q := fun _ => True) (fun _ _ => trivial)).trans_eq frac_true

lemma frac_or {p q : α → Prop} (h : ∀ x, p x → ¬ q x) :
    frac (fun x => p x ∨ q x) = frac p + frac q := by
  classical
  let := Fintype.ofFinite α
  rw [frac_sum, frac_sum, frac_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p x
  · simp [hp, h x hp]
  · simp [hp]

end Frac

private def cylinder (p : TapeBits → Prop) (I : Finset ℕ) :=
  frac (fun x : I → Bool => p (truncBits x))

variable {p q : TapeBits → Prop}

private lemma tendsto_prob (p : TapeBits → Prop) :
    Tendsto (cylinder p) (Ultrafilter.of atTop).toFilter (𝓝 (prob p)) := by
  apply tendsto_nhds_limUnder
  have h : Set.Icc 0 1 ∈ (Ultrafilter.of atTop).map (cylinder p) := by
    change ∀ᶠ I in (Ultrafilter.of atTop).toFilter, cylinder p I ∈ Set.Icc 0 1
    exact .of_forall fun _ => ⟨frac_nonneg _,frac_le_one _⟩
  obtain ⟨x, -, k⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨x, k⟩

lemma prob_congr (h : ∀ w, p w ↔ q w) : prob p = prob q :=
  congrArg prob (funext fun x => propext (h x))

@[simp] lemma prob_true : prob (fun _ => True) = 1 :=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _ => frac_true.symm))

@[simp] lemma prob_false : prob (fun _ => False) = 0 :=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _ => frac_false.symm))

lemma prob_const (a : Prop) [Decidable a] : prob (fun _ => a) = if a then 1 else 0 := by
  by_cases h : a <;> simp [h]

lemma prob_mono (h : ∀ w, p w → q w) : prob p ≤ prob q :=
  le_of_tendsto_of_tendsto' (tendsto_prob p) (tendsto_prob q)
    fun _ => frac_mono fun _ => h _

lemma prob_nonneg (p : TapeBits → Prop) : 0 ≤ prob p :=
  prob_false ▸ prob_mono (fun _ => False.elim)

lemma prob_le_one (p : TapeBits → Prop) : prob p ≤ 1 :=
  prob_true ▸ prob_mono (fun _ _ => trivial)

lemma prob_or (h : ∀ w, p w → ¬ q w) :
    prob (fun w => p w ∨ q w) = prob p + prob q :=
  tendsto_nhds_unique (tendsto_prob _)
    (((tendsto_prob p).add (tendsto_prob q)).congr' (.of_forall fun _ =>
      (frac_or (fun _ => h _)).symm))

lemma prob_split (p q : TapeBits → Prop) :
    prob (fun w => p w ∧ q w) + prob (fun w => p w ∧ ¬ q w) = prob p := by
  rw [← prob_or (fun _ a b => b.2 a.2)]
  exact prob_congr fun w => by by_cases q w <;> simp [*]

lemma prob_not (p : TapeBits → Prop) : prob (fun w => ¬ p w) = 1 - prob p := by
  rw [eq_sub_iff_add_eq, ← prob_or (fun _ h => h), ← prob_true]
  exact prob_congr fun _ => iff_true_intro (not_or_of_imp (fun h => h))

lemma prob_or_le (p q : TapeBits → Prop) :
    prob (fun w => p w ∨ q w) ≤ prob p + prob q := by
  rw [← prob_split (fun w => p w ∨ q w) p]
  exact add_le_add (prob_mono fun _ h => h.2) (prob_mono fun _ h => h.1.resolve_left h.2)

lemma prob_exists_finset (s : Finset α) (p : α → TapeBits → Prop)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ w, p i w → p j w → i = j) :
    prob (fun w => ∃ i ∈ s, p i w) = ∑ i ∈ s, prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi] at *
      rw [prob_or, ih]
      · exact fun _ hj _ hk => h _ (.inr hj) _ (.inr hk)
      · rintro w hw ⟨j,hj,hjw⟩
        exact hi (h j (.inr hj) i (.inl rfl) w hjw hw ▸ hj)

lemma prob_exists [Fintype α] (p : α → TapeBits → Prop)
    (h : ∀ i j w, p i w → p j w → i = j) :
    prob (fun w => ∃ i, p i w) = ∑ i, prob (p i) := by
  simpa using prob_exists_finset Finset.univ p fun _ _ _ _ => h _ _

lemma prob_exists_finset_le (s : Finset α) (p : α → TapeBits → Prop) :
    prob (fun w => ∃ i ∈ s, p i w) ≤ ∑ i ∈ s, prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi]
      exact (prob_or_le ..).trans (add_le_add le_rfl ih)

lemma prob_exists_le [Fintype α] (p : α → TapeBits → Prop) :
    prob (fun w => ∃ i, p i w) ≤ ∑ i, prob (p i) := by
  simpa using prob_exists_finset_le Finset.univ p

lemma prob_partition [Fintype α] (r : TapeBits → α) (p : α → TapeBits → Prop) :
    prob (fun w => p (r w) w) = ∑ a, prob (fun w => r w = a ∧ p a w) := by
  rw [← prob_exists _ (fun _ _ _ h k => h.1.symm.trans k.1)]
  simp

lemma Reg.raw_truncBits {I : Finset ℕ} (x : I → Bool) :
    raw I (truncBits x) = x :=
  funext fun i => dite_eq_left i.property

lemma Gate.apply_truncBits {I : Finset ℕ} {g : Gate} (h : g.On I) (x : I → Bool) :
    g (truncBits x) = truncBits ((Reg.raw I).lower h x) := by
  refine (Reg.raw I).eq_of_eq_and_out ?_ ?_
  · rw [Reg.raw_truncBits, ← Reg.lower_apply (Reg.raw I) h, Reg.raw_truncBits]
  · intro i hi
    rw [h.out _ hi]
    change i ∉ I at hi
    simp [truncBits, hi]

lemma prob_gate (p : TapeBits → Prop) (g : Gate) :
    prob (fun w => p (g w)) = prob p := by
  refine tendsto_nhds_unique ((tendsto_prob _).congr' ?_) (tendsto_prob p)
  apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop g.bits] with I hI
  have h := g.on_bits.mono (Finset.coe_subset.mpr hI)
  unfold cylinder
  simp_rw [Gate.apply_truncBits h]
  exact frac_equiv _ (fun x => p (truncBits x))

lemma prob_gate_congr (g : Gate) (h : ∀ w, p (g w) ↔ q w) : prob p = prob q :=
  (prob_gate p g).symm.trans (prob_congr h)

lemma prob_uniform_of_symm [Finite α] (r : TapeBits → α) (p : TapeBits → Prop)
    (h : ∀ a b, prob (fun w => r w = a ∧ p w) = prob (fun w => r w = b ∧ p w))
    (a : α) :
    prob (fun w => r w = a ∧ p w) = (Nat.card α : ℝ)⁻¹ * prob p := by
  let := Fintype.ofFinite α
  have : Nonempty α := ⟨a⟩
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      prob_partition r (fun _ => p)]
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ _ => h _ _

lemma prob_frac_mul [Finite α] (r : TapeBits → α) (p : TapeBits → Prop)
    (h : ∀ a, prob (fun w => r w = a ∧ p w) = (Nat.card α : ℝ)⁻¹ * prob p)
    (q : α → Prop) :
    prob (fun w => q (r w) ∧ p w) = frac q * prob p := by
  classical
  let := Fintype.ofFinite α
  rw [prob_partition r (fun a w => q a ∧ p w), frac_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : q a <;> simp [ha, h]

lemma Balanced.prob_eq_frac {r : TapeBits → α} (h : Balanced r) (q : α → Prop) :
    prob (fun w => q (r w)) = frac q := by
  have := h.finite
  simpa using prob_frac_mul r (fun _ => True) (by simp [h.prob_eq]) q

lemma Reg.prob_eq_and (r : Reg α) (hp : DependsOn p (r.bits : Set ℕ)ᶜ) (a : α) :
    prob (fun w => r w = a ∧ p w) = (Nat.card α : ℝ)⁻¹ * prob p := by
  classical
  have := r.finite
  refine prob_uniform_of_symm r p (fun a b =>
    prob_gate_congr (r.gate (Equiv.swap b a)) fun w => ?_) a
  rw [hp.gate_eq (r.gate_on _) disjoint_compl_left, gate_apply,
    ← Equiv.eq_symm_apply]
  simp

lemma Reg.balanced (r : Reg α) : Balanced r where
  isLocal := r.isLocal
  finite := r.finite
  prob_eq a := by simpa using r.prob_eq_and (p := fun _ => True) (fun _ _ _ => rfl) a

lemma prob_and_disjoint {I J : Set ℕ} (lp : Local p) (hp : DependsOn p I)
    (hq : DependsOn q J) (d : Disjoint I J) :
    prob (fun w => p w ∧ q w) = prob p * prob q := by
  obtain ⟨B,hB,bi⟩ := lp.shrink hp
  obtain ⟨P,rfl⟩ := (Reg.raw B).factor hB
  unfold Function.comp
  rw [prob_frac_mul _ _ ((Reg.raw B).prob_eq_and
    (hq.mono (fun _ hj hb => Set.disjoint_left.mp d (bi hb) hj))) P,
    (Reg.raw B).balanced.prob_eq_frac P]

lemma prob_rename (h : Local p) (e : ℕ ↪ ℕ) :
    prob (fun w => p (w ∘ e)) = prob p := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨P,rfl⟩ := (Reg.raw B).factor hB
  exact (((Reg.raw B).rename e).balanced.prob_eq_frac P).trans
    ((Reg.raw B).balanced.prob_eq_frac P).symm

lemma prob_trunc {I : Finset ℕ} (h : DependsOn p I) :
    prob p = frac (fun x : I → Bool => p (truncBits x)) := by
  rw [← (Reg.raw I).balanced.prob_eq_frac]
  exact prob_congr fun _ => (h ((Reg.raw I).eq_iff.mp (Reg.raw_truncBits _).symm)).to_iff

lemma prob_trunc_card {I : Finset ℕ} (h : DependsOn p I) :
    prob p * 2 ^ I.card = Nat.card {x : I → Bool // p (truncBits x)} := by
  rw [prob_trunc h, frac, (Reg.raw I).card_eq, Reg.raw_bits, Nat.cast_pow, Nat.cast_ofNat]
  exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)

lemma prob_pos_iff (h : Local p) : 0 < prob p ↔ ∃ w, p w := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨P,rfl⟩ := (Reg.raw B).factor hB
  unfold Function.comp
  rw [(Reg.raw B).balanced.prob_eq_frac P, frac,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr Nat.card_pos),
    Nat.cast_pos, Nat.card_pos_iff, and_iff_left (inferInstanceAs (Finite _)),
    nonempty_subtype, (Reg.raw B).surjective.exists]

lemma prob_zero_iff (h : Local p) : prob p = 0 ↔ ∀ w, ¬ p w := by
  rw [← not_exists, ← prob_pos_iff h, not_lt]
  exact ⟨le_of_eq, fun k => k.antisymm (prob_nonneg p)⟩

end OAI.NumberTheory.ShaFiniteness
