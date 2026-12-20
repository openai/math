module
public import OAI.NumberTheory.ShaFiniteness.Op.House

/-! # Operator cost calculus -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable {n : ℕˢ}

theorem cast_nonneg (n : ℕˢ) : 0 ≤ (n : ℝˢ) := trop_hnatCast n

theorem cast_pos (h : 1 ≺ (n : ℝˢ)) : 0 < (n : ℝˢ) := by
  have := cast_nonneg n
  trop

theorem st_div_of_small {x : ℝˢ} (_hn : 1 ≺ (n : ℝˢ)) (hx : x ≺ (n : ℝˢ)) :
    HasSt (x / n) 0 := by
  refine HasSt.zero.of_approx ?_
  trop

theorem st_std_div (hn : 1 ≺ (n : ℝˢ)) (x : ℝ) : HasSt (std x / (n : ℝˢ)) 0 :=
  st_div_of_small hn (by trop)

variable [NumberField K]

theorem Good.hasSt (h : A.Good n) : HasSt (A.logHouse / n) (A.cost n) := by
  have := h.bound
  apply has_sts; trop

theorem Good.cost_nonneg (h : A.Good n) : 0 ≤ A.cost n :=
  (HasSt.zero.le h.hasSt).mpr (.of_le (div_nonneg A.logHouse_nonneg (cast_nonneg n)))

theorem From.good {S' : NSA.Obj.{0}} {G' : Type} [Group G'] [HIdx S'] {C : Op S' K G'}
    (h : A.From C) (hs : A.FiniteSupport) (k : C.Good n) : A.Good n := by
  refine ⟨hs, h.integral k.integral, ?_⟩
  have := h.logHouse_le
  have := A.logHouse_nonneg
  have := k.bound
  trop

theorem From.cost_le {S' : NSA.Obj.{0}} {G' : Type} [Group G'] [HIdx S'] {C : Op S' K G'}
    (h : A.From C) (hs : A.FiniteSupport) (k : C.Good n) : A.cost n ≤ C.cost n :=
  ((h.good hs k).hasSt.le k.hasSt).mpr
    (.of_le (div_le_div_of_nonneg_right h.logHouse_le (cast_nonneg n)))

theorem Binary.good (h : A.Binary) (hs : A.FiniteSupport) : A.Good n :=
  ⟨hs, h.integral, by rw [h.logHouse]; trop⟩

theorem Binary.cost (h : A.Binary) (n : ℕˢ) : A.cost n = 0 := by
  rw [Op.cost, h.logHouse, zero_div]
  exact HasSt.zero.sts_eq

theorem Good.piece (h : A.Good n) (g : G) : (A.piece g).Good n :=
  (piece_from A g).good (pure_piece A g).supp h

theorem Good.cost_piece_le (h : A.Good n) (g : G) : (A.piece g).cost n ≤ A.cost n :=
  (piece_from A g).cost_le (pure_piece A g).supp h

theorem Good.neg (h : A.Good n) : (-A).Good n :=
  ⟨h.supp.neg, h.integral.neg, by rw [logHouse_neg]; exact h.bound⟩

@[simp] theorem cost_neg (A : Op S K G) (n : ℕˢ) : (-A).cost n = A.cost n := by simp [cost]

@[simp] theorem good_zero : (0 : Op S K G).Good n :=
  (binary_zero).good pure_zero.supp

@[simp] theorem cost_zero (n : ℕˢ) : (0 : Op S K G).cost n = 0 :=
  (binary_zero).cost n

@[simp] theorem good_one : (1 : Op S K G).Good n :=
  (binary_one).good pure_one.supp

@[simp] theorem cost_one (n : ℕˢ) : (1 : Op S K G).cost n = 0 :=
  (binary_one).cost n

@[simp] theorem good_mask (f : IPred S) : (mask f : Op S K G).Good n :=
  (binary_mask f).good (pure_mask f).supp

@[simp] theorem cost_mask (n : ℕˢ) (f : IPred S) : (mask f : Op S K G).cost n = 0 :=
  (binary_mask f).cost n

@[simp] theorem good_gate (g : G) : (gate g : Op S K G).Good n :=
  (binary_gate g).good (finiteSupport_gate g)

@[simp] theorem cost_gate (n : ℕˢ) (g : G) : (gate g : Op S K G).cost n = 0 :=
  (binary_gate g).cost n

variable [Fits S n]

theorem Bdd.good {x : ℝˢ} {c : ℝ} (h : A.Bdd x) (hs : A.FiniteSupport)
    (hi : A.Integral) (hx : HasSt (x / n) c) (hc : 0 ≤ c) :
    A.Good n ∧ A.cost n ≤ c := by
  have hn := cast_pos (Fits.large S (n := n))
  have hm : HasSt (max x 0 / n) c := by
    simpa [←max_div_div_right hn.le, hc] using hx.max HasSt.zero
  have le := (h.mono (le_max_left x 0)).logHouse_le (le_max_right ..)
  have hg : A.Good n := ⟨hs, hi, by have := A.logHouse_nonneg; have := hm.bdd; trop⟩
  exact ⟨hg, (hg.hasSt.le hm).mpr (.of_le (div_le_div_of_nonneg_right le hn.le))⟩

private theorem add_aux (h : A.Good n) (k : B.Good n) :
    (A+B).Good n ∧ (A+B).cost n ≤ max (A.cost n) (B.cost n) := by
  apply (A.bdd_logHouse.add B.bdd_logHouse).good (h.supp.add k.supp) (h.integral.add k.integral)
  · rw [add_div, ←max_div_div_right (cast_nonneg n)]
    have hn := Fits.large S (n := n)
    simpa using (h.hasSt.max k.hasSt).add (st_div_of_small hn hn)
  · exact h.cost_nonneg.trans (le_max_left ..)

private theorem mul_aux (h : A.Good n) (k : B.Good n) :
    (A*B).Good n ∧ (A*B).cost n ≤ A.cost n + B.cost n := by
  obtain ⟨s, hs⟩ := h.supp.finset
  apply (A.bdd_logHouse.mul B.bdd_logHouse hs).good (h.supp.mul k.supp) (h.integral.mul k.integral)
  · simp only [add_div]
    have hn := Fits.large S (n := n)
    simpa using ((h.hasSt.add k.hasSt).add (st_std_div hn (s.card : ℝ))).add
      (st_div_of_small hn Fits.small)
  · exact add_nonneg h.cost_nonneg k.cost_nonneg

theorem Good.add (h : A.Good n) (k : B.Good n) : (A+B).Good n := (add_aux h k).1

theorem Good.cost_add_le (h : A.Good n) (k : B.Good n) :
    (A+B).cost n ≤ max (A.cost n) (B.cost n) := (add_aux h k).2

theorem Good.mul (h : A.Good n) (k : B.Good n) : (A*B).Good n := (mul_aux h k).1

theorem Good.cost_mul_le (h : A.Good n) (k : B.Good n) :
    (A*B).cost n ≤ A.cost n + B.cost n := (mul_aux h k).2

theorem Good.sub (h : A.Good n) (k : B.Good n) : (A-B).Good n := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Good.cost_sub_le (h : A.Good n) (k : B.Good n) :
    (A-B).cost n ≤ max (A.cost n) (B.cost n) := by
  simpa [sub_eq_add_neg] using h.cost_add_le k.neg

variable {ι : Type*} {s : Finset ι} {f : ι → Op S K G}

theorem good_sum (h : ∀ i ∈ s, (f i).Good n) : (∑ i ∈ s, f i).Good n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem cost_sum_le {c : ℝ} (h : ∀ i ∈ s, (f i).Good n) (hc : 0 ≤ c)
    (k : ∀ i ∈ s, (f i).cost n ≤ c) : (∑ i ∈ s, f i).cost n ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h k
    exact (h.1.cost_add_le (good_sum h.2)).trans (max_le k.1 (ih h.2 k.2))

end OAI.NumberTheory.ShaFiniteness.Op
