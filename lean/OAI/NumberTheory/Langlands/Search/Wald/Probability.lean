module

public import OAI.NumberTheory.Langlands.Search.GaussLaw
public import OAI.NumberTheory.Langlands.Search.Wald.Walk

/-!
# Wald one-lane probability estimates

Survival below is bounded via exponential tilting up to the first crossing.
The null stream estimate uses just Gaussian tails.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Wald
open MeasureTheory

variable {R : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
  {X : Fin R → G.Var} {v : ℝ}

/-! ### Survival -/

section Survival

variable (a : ℕ) (q : ℝ)

private def firstCross (u : ℕ) (z : Fin R → ℝ) : Prop :=
  a ≤ u ∧ total z a u ≤ -q ∧
    ∀ t, a ≤ t → t < u → -q < total z a t

@[local fun_prop] private lemma measurable_first {x : Ω → Fin R → ℝ}
    (hx : Measurable x) (u : ℕ) :
    Measurable (fun ω => firstCross a q u (x ω)) := by
  unfold firstCross
  fun_prop

private lemma exists_first {z : Fin R → ℝ} (h : ¬ survives z a q) :
    ∃ u : Fin (R + 1), firstCross a q u.val z := by
  classical
  unfold survives at h
  push Not at h
  obtain ⟨hu, hau, eh⟩ := Nat.find_spec h
  refine ⟨⟨Nat.find h, Nat.lt_succ_of_le hu⟩, hau, eh, fun t ht htu => ?_⟩
  exact lt_of_not_ge fun e => Nat.find_min h htu ⟨htu.le.trans hu, ht, e⟩

private lemma unique_first {z : Fin R → ℝ} {u t : ℕ}
    (h : firstCross a q u z) (h' : firstCross a q t z) : u = t := by
  rcases lt_trichotomy u t with e | e | e
  · exact ((h'.2.2 _ h.1 e).not_ge h.2.1).elim
  · exact e
  · exact ((h.2.2 _ h'.1 e).not_ge h'.2.1).elim

private lemma first_of_eq {z z' : Fin R → ℝ} {u : ℕ}
    (h : ∀ j ∈ segment R a u, z j = z' j)
    (h' : firstCross a q u z) : firstCross a q u z' := by
  have eq {t} (ht : t ≤ u) : total z a t = total z' a t :=
    total_congr fun j hj hj' => h j (mem_segment.mpr ⟨hj, hj'.trans_le ht⟩)
  exact ⟨h'.1, (eq le_rfl).symm.trans_le h'.2.1, fun t ht htu =>
    (h'.2.2 t ht htu).trans_eq (eq htu.le)⟩

open GSpace.Var

private lemma compare_first (h : GSpace.Diagonal X (fun _ => v)) (u : ℕ) :
    μ.real {ω | firstCross a q u (fun j => X j ω + v / 2)} * Real.exp q ≤
      μ.real {ω | firstCross a q u (fun j => X j ω - v / 2)} := by
  have := G.prob
  let Z := -(∑ j ∈ segment R a u, X j)
  let s := {ω | firstCross a q u (fun j => X j ω + v / 2)}
  have ms : MeasurableSet s := measurableSet_setOfPred.mpr (by fun_prop)
  refine (Z.le_tilted ms q (.of_forall fun ω hω => ?_)).trans ?_
  · have e := hω.2.1
    rw [total, Finset.sum_add_distrib, ← Finset.sum_div] at e
    unfold Z
    rw [GSpace.Var.neg_apply, GSpace.Var.sum_apply, cov_neg_left, cov_neg_right, neg_neg,
      h.cov_partials, Finset.inter_self]
    linarith only [e]
  · have m : MeasurableSet {x : Fin R → ℝ | firstCross a q u (fun j => x j + v / 2)} :=
      measurableSet_setOfPred.mpr (by fun_prop)
    refine (Z.tilted_event X m).trans_le (measureReal_mono fun ω hω => ?_)
    change firstCross a q u (fun j => (X j ω + Z.cov (X j)) + v / 2) at hω
    refine first_of_eq a q (fun j hj => ?_) hω
    unfold Z
    rw [cov_neg_left, cov_comm, h.cov_partial, ite_eq_left hj]
    ring

public lemma prob_survives (h : GSpace.Diagonal X (fun _ => v)) :
    1 - Real.exp (-q) ≤ μ.real {ω | survives (fun j => X j ω + v / 2) a q} := by
  have := G.prob
  let s := {ω | survives (fun j => X j ω + v / 2) a q}
  have ms : MeasurableSet s := measurableSet_setOfPred.mpr (by fun_prop)
  let p (u : Fin (R + 1)) := {ω | firstCross a q u.val (fun j => X j ω + v / 2)}
  let n (u : Fin (R + 1)) := {ω | firstCross a q u.val (fun j => X j ω - v / 2)}
  have sub : sᶜ ⊆ ⋃ u, p u :=
    fun _ hω => Set.mem_iUnion.mpr (exists_first a q hω)
  have dis : Pairwise (fun i j => Disjoint (n i) (n j)) :=
    fun _ _ he => Set.disjoint_left.mpr fun _ hi hj =>
      he (Fin.ext (unique_first a q hi hj))
  have mn (u) : MeasurableSet (n u) := measurableSet_setOfPred.mpr (by fun_prop)
  rw [sub_le_comm, ← probReal_compl_eq_one_sub ms, Real.exp_neg, ← one_div,
    le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (∑ u, μ.real (p u)) * Real.exp q := mul_le_mul_of_nonneg_right
      ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)) (Real.exp_pos _).le
    _ ≤ ∑ u, μ.real (n u) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => compare_first a q h _
    _ ≤ 1 := by
      rw [← measureReal_iUnion_fintype dis mn]
      exact measureReal_le_one

end Survival

/-! ### Null errors -/

/-- Sufficient margins in one lane for tiny null error. -/
public structure Margin (ε v b : ℝ) (R L : ℕ) : Prop where
  pos : 0 < v
  end_gap : b * Real.sqrt (R * v) ≤ R * drift ε v - ε * L
  step_gap : b * Real.sqrt v ≤ ε ^ 2 - drift ε v

variable {ε b : ℝ} {L : ℕ}

private lemma tail (Y : G.Var) (hb : 0 ≤ b) {w : ℝ} (hw : 0 < w)
    (h : Y.cov Y = w) :
    μ.real {ω | b * Real.sqrt w ≤ Y ω} ≤ Real.exp (-(b ^ 2) / 2) := by
  refine (Y.tail_le (by positivity) hw h.le).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hw.le]
  congr 1
  field_simp

public lemma union_bound {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    (s : ι → Set Ω) {c : ℝ} (h : ∀ i, μ.real (s i) ≤ c) :
    μ.real (⋃ i, s i) ≤ Fintype.card ι * c := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => h i)

public lemma prob_not_goodNull (h : GSpace.Diagonal X (fun _ => v))
    (hb : 0 ≤ b) (hR : 0 < R) (m : Margin ε v b R L) :
    μ.real {ω | ¬goodNull ε (fun j => X j ω - drift ε v) L} ≤
      (1 + R) * Real.exp (-(b ^ 2) / 2) := by
  have := G.prob
  let Y := ∑ j, X j
  let s := {ω | b * Real.sqrt (R * v) ≤ Y ω}
  let t (j) := {ω | b * Real.sqrt v ≤ -(X j ω)}
  have sub : {ω | ¬goodNull ε (fun j => X j ω - drift ε v) L} ⊆ s ∪ ⋃ j, t j := by
    intro ω hω
    change ¬goodNull .. at hω
    rcases not_and_or.mp hω with e | e
    · left
      refine m.end_gap.trans ?_
      rw [total_end, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at e
      unfold Y
      rw [GSpace.Var.sum_apply]
      linarith only [lt_of_not_ge e]
    · right
      obtain ⟨j, hj⟩ := not_forall.mp e
      refine Set.mem_iUnion.mpr ⟨j, m.step_gap.trans ?_⟩
      linarith only [lt_of_not_ge hj]
  rw [add_mul, one_mul]
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add ?_ ?_))
  · exact tail Y hb (mul_pos (Nat.cast_pos.mpr hR) m.pos) (by
      simp [Y, h.cov_partials])
  · simpa using (union_bound t (μ := μ) fun j => tail (-(X j)) hb m.pos (by simp [h.self]))

end OAI.NumberTheory.Langlands.Search.Wald
