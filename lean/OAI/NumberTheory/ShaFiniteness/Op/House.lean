module
public import OAI.NumberTheory.ShaFiniteness.Op.Integral

/-! # Internal operator costs -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {x y : ℝˢ}

theorem Bdd.mono (h : A.Bdd x) (e : x ≤ y) : A.Bdd y := by
  standardize with h e
  exact fun _ _ _ _ => (h ..).trans (Real.exp_le_exp.mpr e)

theorem Bdd.logHouse_le (h : A.Bdd x) (hx : 0 ≤ x) : A.logHouse ≤ x := by
  standardize with h hx
  exact csInf_le ⟨0, fun _ he => he.1⟩ ⟨hx, h⟩

theorem Binary.bdd (h : A.Binary) : A.Bdd 0 := by
  standardize with h
  intro i j g v
  rcases h i j g with e|e <;> rw [e] <;> simp

variable [NumberField K]

private theorem house_spec (A : Op S K G) : 0 ≤ A.logHouse ∧ A.Bdd A.logHouse := by
  have hf : ★(Finite S) := by
    let f := HIdx.idxFin (I := S)
    exact ★(@Finite.of_fintype S f)
  standardize with hf
  let s := {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}
  change sInf s ∈ s
  refine IsClosed.csInf_mem ?_ ?_ ⟨0, fun _ hc => hc.1⟩
  · unfold s
    rw [Set.ofPred_and]
    refine isClosed_Ici.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
      isClosed_iInter fun _ => isClosed_le continuous_const Real.continuous_exp
  obtain ⟨M, h⟩ := Finite.exists_le fun t :
      (Σ i : S, Σ j : S, (A i j).coeff.support) × Arch K => ‖t.2 ((A t.1.1 t.1.2.1).coeff t.1.2.2)‖
  refine ⟨max 0 M, le_max_left _ _, fun i j g v => ?_⟩
  by_cases e : (A i j).coeff g = 0
  · simp [e, Real.exp_nonneg]
  refine le_trans (h (⟨i,j,g, Finsupp.mem_support_iff.mpr e⟩, v)) ?_
  linarith [Real.add_one_le_exp (max 0 M), le_max_right (0 : ℝ) M]

theorem bdd_logHouse (A : Op S K G) : A.Bdd A.logHouse := (house_spec A).2
theorem logHouse_nonneg (A : Op S K G) : 0 ≤ A.logHouse := (house_spec A).1

theorem logHouse_le_iff : A.logHouse ≤ x ↔ 0 ≤ x ∧ A.Bdd x :=
  ⟨fun e => ⟨A.logHouse_nonneg.trans e, A.bdd_logHouse.mono e⟩,
   fun ⟨h,k⟩ => k.logHouse_le h⟩

theorem From.bdd {S' : NSA.Obj.{0}} {G' : Type} {C : Op S' K G'}
    (h : A.From C) (k : C.Bdd x) : A.Bdd x := by
  standardize with h k
  intro i j g v
  rcases h i j g with e|⟨_,_,_,e⟩ <;> rw [e]
  · simp [Real.exp_nonneg]
  · exact k ..

theorem From.logHouse_le {S' : NSA.Obj.{0}} {G' : Type} [Group G'] [HIdx S'] {C : Op S' K G'}
    (h : A.From C) : A.logHouse ≤ C.logHouse :=
  (h.bdd C.bdd_logHouse).logHouse_le C.logHouse_nonneg

theorem Binary.logHouse (h : A.Binary) : A.logHouse = 0 :=
  (h.bdd.logHouse_le le_rfl).antisymm A.logHouse_nonneg

@[simp] theorem logHouse_neg (A : Op S K G) : (-A).logHouse = A.logHouse := by
  standardize; simp

theorem Bdd.neg (h : A.Bdd x) : (-A).Bdd x := by standardize with h; simpa

theorem Bdd.add (h : A.Bdd x) (k : B.Bdd y) : (A+B).Bdd (max x y + 1) := by
  standardize with h k
  intro i j g v
  simp only [Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (h ..) (k ..)).trans ?_)
  rw [Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (le_max_left x y), Real.exp_le_exp.mpr (le_max_right x y),
    Real.add_one_le_exp 1, Real.exp_pos (max x y)]

private lemma norm_sum_aux {ι : Type} (s : Finset ι) {f : ι → ℂ} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ Real.exp b) (h : ∀ i, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i ∈ s, f i‖ ≤ Real.exp (a + b) := by
  refine (norm_sum_le_of_le _ fun i _ => h i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)

theorem Bdd.mul (h : A.Bdd x) (k : B.Bdd y) {s : Finset G} (hs : A.Supported s) :
    (A*B).Bdd (x + y + std (s.card : ℝ) + hlog (hcard S)) := by
  standardize with h k hs
  intro i j g v
  rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum,
    Nat.card_eq_fintype_card]
  have : Nonempty S := ⟨i⟩
  refine norm_sum_aux _ (by rw [Finset.card_univ, Real.exp_log (by positivity)]) ?_
  intro l
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
  have sub : (A i l).coeff.support ⊆ s := fun g hg => hs i l g (Finsupp.mem_support_iff.mp hg)
  have le := Finset.card_le_card sub
  refine norm_sum_aux _ ((Nat.cast_le.mpr le).trans ?_) ?_
  · linarith [Real.add_one_le_exp s.card]
  intro g'
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (h ..) (k ..) (norm_nonneg _) (Real.exp_nonneg _)

@[internal] def archBdd (a : Hy K) (x : ℝˢ) : Prop :=
  ★(∀ v : Arch K, ‖v a‖ ≤ Real.exp x)

theorem bdd_iff : A.Bdd x ↔ ∀ i j g, archBdd (A.coeff i j g) x := by standardize; rfl

theorem bdd_scalar {a : Hy K} (ha : archBdd a x) : (scalar a : Op S K G).Bdd x :=
  bdd_iff.mpr fun _ _ _ => by
    rw [coeff_scalar]; split
    · exact ha
    · standardize; simp [Real.exp_nonneg]

theorem bdd_scalar_iff [Nonempty S] {a : Hy K} :
    (scalar a : Op S K G).Bdd x ↔ archBdd a x := by
  inhabit S.El
  exact ⟨fun h => by simpa [coeff_scalar] using bdd_iff.mp h default default 1, bdd_scalar⟩

theorem Bdd.scalar_mul (h : A.Bdd x) {a : Hy K} (ha : archBdd a y) :
    (scalar a * A).Bdd (y+x) := by
  refine bdd_iff.mpr fun i j g => ?_
  rw [coeff_scalar_mul]
  standardize with h ha
  intro v
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (ha _) (h ..) (norm_nonneg _) (Real.exp_nonneg _)

end OAI.NumberTheory.ShaFiniteness.Op
