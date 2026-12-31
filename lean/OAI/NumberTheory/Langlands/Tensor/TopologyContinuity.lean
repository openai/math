module

public import OAI.NumberTheory.Langlands.Tensor.TopologyCompact

/-! # Joint continuity in prices, entries and positions -/

noncomputable section

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

/-- Mixed-norm inequality, in soft coordinates. -/
theorem soft_interchange {ι κ : Type*} [Finite ι] [Finite κ]
    {w v : ℝ} (hw : 0 ≤ w) (hv : w ≤ v) (f : ι → κ → WithBot ℝ) :
    soft w (fun i => soft v (f i)) ≤ soft v (fun j => soft w (fun i => f i j)) := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hv
  let R := soft (w+z) (fun j => soft w (fun i => f i j))
  obtain ⟨q,hq,hqs,h⟩ := soft_exists_credit (hw.trans hv)
    (fun j => soft w (fun i => f i j))
  choose r hr hrs k using fun j => soft_exists_credit hw (fun i => f i j)
  let g (p : ι × κ) := R + ↑w * wlog (q p.2 * r p.2 p.1)
  apply le_trans (b := soft w g)
  · rw [soft_prod w g]
    apply soft_mono
    intro i
    refine le_trans ?_ ((soft_subadd hw hz (fun j => g (i,j)) (fun j => ↑z * wlog (q j))).trans ?_)
    · apply soft_mono
      intro j
      refine (k j i).trans ((add_le_add_left (h j) _).trans ?_)
      dsimp only [g,R]
      rw [wlog_mul (hq j) (hr j i), coe_mul_add, coe_add_mul hw hz]
      exact le_of_eq (by ac_rfl)
    · refine add_le_of_nonpos_right ?_
      exact soft_le_credit hz q hq hqs (by simp)
  · refine soft_le_credit hw (fun p => q p.2 * r p.2 p.1)
      (fun _ => mul_nonneg (hq _) (hr _ _)) ?_ (fun _ => le_rfl)
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simp only [finsum_eq_sum_of_fintype] at hrs hqs ⊢
    rw [Fintype.sum_prod_type_right]
    simp only [← Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hq j) (hrs j))).trans hqs

variable {ι : Type*} {l : Filter ι}

/-- A monotone squeeze variant, e.g. to control differing prices. -/
theorem tendsto_compare {E : Type*} [LinearOrder E] [TopologicalSpace E]
    [OrderTopology E] {f g : ι → E} {a : E}
    (hf : Tendsto f l (𝓝 a)) (T : ι → E → E)
    (ht : ∀ ⦃u b⦄, Tendsto u l (𝓝 b) → Tendsto (fun i => T i (u i)) l (𝓝 b))
    (hm : ∀ i, Monotone (T i))
    (h : ∀ᶠ i in l, g i ≤ T i (f i) ∧ f i ≤ T i (g i)) :
    Tendsto g l (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hba
    filter_upwards [h,(ht tendsto_const_nhds).eventually_lt hf hba]
      with i hi he
    exact (hm i).reflect_lt (he.trans_le hi.2)
  · intro b hab
    filter_upwards [h,(ht hf).eventually_lt_const hab] with i hi he
    exact hi.1.trans_lt he

/-- Continuity via soft triangle inequality. -/
theorem tendsto_seminorm {G : Type*} [AddCommGroup G]
    {f g : ι → G} {P : ι → G → WithBot ℝ} {a} {v : ι → ℝ} {w : ℝ}
    (hf : Tendsto (fun i => P i (f i)) l (𝓝 a))
    (hd : Tendsto (fun i => P i (g i - f i)) l (𝓝 ⊥))
    (hw : Tendsto v l (𝓝 w))
    (hn : ∀ᶠ i in l, ∀ x, P i (-x) = P i x)
    (ht : ∀ᶠ i in l, ∀ t : Bool → G, P i (∑ b, t b) ≤ soft (v i) (fun b => P i (t b))) :
    Tendsto (fun i => P i (g i)) l (𝓝 a) := by
  apply tendsto_compare hf (fun i b => soft (v i)
    (fun j : Bool => if j then b else P i (g i - f i)))
  · intro u b hu
    have e : soft w (fun j : Bool => if j then b else ⊥) = b := by
      rw [← soft_of_injective w (f := fun _ : Unit => b) (fun _ => true)
        (Function.injective_of_subsingleton _) (by simp), soft_singleton _ _ ()]
      simp
    rw [← e]
    exact tendsto_soft hw (by rintro (_|_); exact hd; exact hu)
  · intro i b c hbc
    exact soft_mono (by rintro (_|_); exact le_rfl; exact hbc)
  filter_upwards [hn,ht] with i neg t
  have key (x y : G) : P i y ≤ soft (v i) (fun j : Bool => if j then P i x else P i (y-x)) := by
    simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      add_sub_cancel, apply_ite (P i)] using t (fun j => if j then x else y-x)
  exact ⟨key .., by rw [← neg (g i - f i),neg_sub]; exact key ..⟩

variable {X Y K α β : Type} [Field K] [Finite α] [Finite β]

namespace Tariff
variable (τ : Tariff K)

theorem tendsto_charge {f : ι → K} {a : K}
    (h : Tendsto (fun i => τ.charge (f i - a)) l (𝓝 ⊥)) :
    Tendsto (fun i => τ.charge (f i)) l (𝓝 (τ.charge a)) :=
  tendsto_seminorm (P := fun _ => τ.charge) tendsto_const_nhds h tendsto_const_nhds
    (Eventually.of_forall fun _ => τ.charge_neg)
    (Eventually.of_forall fun _ => τ.charge_sum)

theorem tendsto_vec {f : ι → α → K} {t}
    (h : ∀ a, Tendsto (fun i => τ.charge (f i a - t a)) l (𝓝 ⊥)) :
    Tendsto (fun i => τ.vec (f i)) l (𝓝 (τ.vec t)) := by
  simp only [vec_eq]
  exact tendsto_soft tendsto_const_nhds (fun a => τ.tendsto_charge (h a))

variable {J : Type*} [Fintype J]

theorem vec_sum (t : J → α → K) :
    τ.vec (∑ j, t j) ≤ soft (τ.side + τ.side) (fun j => τ.vec (t j)) := by
  simp only [vec_eq, Finset.sum_apply]
  exact (soft_mono (fun a => τ.charge_sum (fun j => t j a))).trans
    (soft_interchange τ.side_nonneg (le_add_of_nonneg_right τ.side_nonneg) _)

theorem op_sum (M : J → Matrix β α K) :
    τ.op (∑ j, M j) ≤ soft (τ.side + τ.side) (fun j => τ.op (M j)) := by
  rw [op_le_iff]
  intro t
  have e : onVec (∑ j, M j) t = ∑ j, onVec (M j) t := by
    let := Fintype.ofFinite α
    ext
    simp only [onVec, finsum_eq_sum_of_fintype, Finset.sum_apply,
      Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  change τ.vec (onVec _ _) ≤ _
  rw [e, ← soft_add]
  exact (τ.vec_sum _).trans (soft_mono (fun j => τ.vec_action (M j) t))

@[simp] theorem op_neg (M : Matrix β α K) : τ.op (-M) = τ.op M := by
  apply eq_of_forall_ge_iff
  intro a
  simp only [op_le_iff, vec_eq, Matrix.neg_apply, neg_mul, finsum_neg_distrib, charge_neg]

theorem tendsto_op {M : ι → Matrix β α K} {N}
    (h : ∀ i j, Tendsto (fun k => τ.charge (M k i j - N i j)) l (𝓝 ⊥)) :
    Tendsto (fun k => τ.op (M k)) l (𝓝 (τ.op N)) := by
  refine tendsto_seminorm (P := fun _ => τ.op) (f := fun _ => N)
    tendsto_const_nhds ?_ tendsto_const_nhds
    (Eventually.of_forall fun _ => τ.op_neg)
    (Eventually.of_forall fun _ => τ.op_sum)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => bot_le) (fun _ => τ.op_le_vec _)
  simp_rw [vec_eq]
  rw [← soft_eq_bot.mpr (fun _ : β × α => rfl)]
  exact tendsto_soft tendsto_const_nhds (fun i => h _ _)

end Tariff

namespace Price

variable {τ : Tariff K} {P : ι → Price X K} {p : Price X K}

theorem WeakLaw.tendsto (A : Format X α) {t : ι → α → K} {u}
    (hp : Tendsto P l (𝓝 p)) (h : ∀ᶠ i in l, (P i).WeakLaw τ)
    (ht : ∀ a, Tendsto (fun i => τ.charge (t i a - u a)) l (𝓝 ⊥)) :
    Tendsto (fun i => (P i).eval A (t i)) l (𝓝 (p.eval A u)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have weak := WeakLaw.limit hp h
  rcases A.support.eq_empty_or_nonempty with e | hs
  · cases isEmpty_or_nonempty α
    · exact (tendsto_eval hp A u).congr (fun _ => by congr 1; exact Subsingleton.elim ..)
    let a := Classical.arbitrary α
    have fa (b : α) : b = a := A.sep (fun _ => A.on_support (by simp [e]) ..)
    rw [weak.spike A u a (fun b ne => (ne (fa b)).elim)]
    exact (τ.tendsto_charge (ht a)).congr' (h.mono fun i k =>
      (k.spike A (t i) a (fun b ne => (ne (fa b)).elim)).symm)
  have w := (tendsto_width hp weak A.support).add
    (tendsto_const_nhds (x := (A.support.card + 1)*τ.side))
  refine tendsto_seminorm (P := fun i => (P i).eval A)
    (tendsto_eval hp A u) ?_ w (h.mono fun _ k => k.eval_neg A) ?_
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
      (Eventually.of_forall fun _ => bot_le)
      (h.mono fun i k => k.entries_upper hs A.on_support (t i - u))
    rw [← soft_eq_bot.mpr (fun _ : α => rfl)]
    exact tendsto_soft w ht
  filter_upwards [h] with i k v
  simpa only [finsum_eq_sum_of_fintype, ← Finset.sum_apply] using
    k.sum_le _ hs A.on_support v

theorem tendsto_along {f : Y → X} {g : ι → Y → X}
    (hp : Tendsto P l (𝓝 p)) (h : ∀ᶠ i in l, (P i).Law τ)
    (hg : ∀ y, Tendsto (fun i => (P i).gap τ (f y) (g i y)) l (𝓝 0)) :
    Tendsto (fun i => (P i).along (g i)) l (𝓝 (p.along f)) := by
  rw [tendsto_iff]
  intro _ _ A t
  simp only [along_eval]
  let S (i : ι) := ∑ y ∈ A.support, (P i).gap τ (f y) (g i y) *
    Real.log (Nat.card (A.Key y))
  apply tendsto_compare (tendsto_eval hp (A.map f) t) (fun i b => b + ↑(S i))
  · have lim : Tendsto S l (𝓝 0) := by
      simpa using tendsto_finsetSum A.support (fun y _ => (hg y).mul
        (tendsto_const_nhds (x := Real.log (Nat.card (A.Key y)))))
    intro u b hu
    simpa using hu.add ((WithBot.continuous_coe.tendsto _).comp lim)
  · exact fun _ _ _ he => add_le_add_left he _
  filter_upwards [h] with i k
  constructor
  · exact k.map_move f (g i) A.on_support t
  · unfold S
    simpa only [gap_comm] using k.map_move (g i) f A.on_support t

end Price
end OAI.NumberTheory.Langlands.Tensor
