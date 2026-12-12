module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogCoeff

/-!
# Multiple zeta series convergence

We check it using the coefficient bounds and at the same time relate the
three-letter series to actual MZVs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace SeriesProof

open Finset Filter Topology
open Confluence Letter

abbrev Tuple (d : ℕ) := {m : Fin d → ℕ // StrictMono m}

variable {d : ℕ}

def Below (n : ℕ) (m : Tuple d) : Prop := ∀ i, m.val i < n

theorem finite_below (d n : ℕ) : Set.Finite {m : Tuple d | Below n m} := by
  exact ((Set.Finite.pi fun _ : Fin d => Set.finite_Iio n).preimage
    (Subtype.val_injective (p := StrictMono)).injOn).subset (fun m hm i _ => hm i)

def box (d n : ℕ) : Finset (Tuple d) := (finite_below d n).toFinset

theorem mem_box {m : Tuple d} {n : ℕ} : m ∈ box d n ↔ Below n m :=
  Set.Finite.mem_toFinset _

theorem mono_box (d : ℕ) : Monotone (box d) :=
  fun _ _ h _ hm => mem_box.mpr fun i => (mem_box.mp hm i).trans_le h

theorem tendsto_box (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ n in atTop, ∀ ⦃m⦄, m ∈ s → m ∈ box d n
  rw [eventually_all_finset]
  intro m _
  simp only [mem_box, Below]
  exact eventually_all.mpr fun _ => eventually_gt_atTop _

theorem mem_box_succ {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) n ↔ m.val (Fin.last d) < n :=
  mem_box.trans ⟨fun h => h _, fun h _ => (m.2.monotone (Fin.le_last _)).trans_lt h⟩

theorem box_zero (d : ℕ) : box (d+1) 0 = ∅ := by ext; simp [mem_box_succ]

theorem mem_box_diff {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) (n+1) \ box (d+1) n ↔ m.val (Fin.last d) = n := by
  rw [Finset.mem_sdiff, mem_box_succ, mem_box_succ]; omega

def init (m : Tuple (d+1)) : Tuple d :=
  ⟨fun i => m.val i.castSucc, fun _ _ h => m.2 h⟩

def snoc {n : ℕ} (m : Tuple d) (hm : m ∈ box d n) : Tuple (d+1) :=
  ⟨Fin.snoc m.val n, by
    intro i j h
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using mem_box.mp hm i
      | cast j => simpa using m.2 (show i < j from h)⟩

def partialValue (s : Fin d → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ box d n, ∏ i : Fin d, 1 / ((m.val i : ℝ) + 1) ^ s i

theorem partialValue_diff (s : Fin (d+1) → ℕ) (n : ℕ) :
    partialValue s (n+1) - partialValue s n =
      partialValue (fun i => s i.castSucc) n / (n+1) ^ s (Fin.last d) := by
  unfold partialValue
  rw [← sum_sdiff_eq_sub (mono_box _ (Nat.le_succ n)), sum_div]
  refine sum_bij' (fun x _ => init x) snoc ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_box.mpr fun i => (x.2 (Fin.castSucc_lt_last i)).trans_eq (mem_box_diff.mp hx)
  · intro y hy
    rw [mem_box_diff]
    simp [snoc]
  · intro x hx
    apply Subtype.ext; funext i
    cases i using Fin.lastCases <;> simp [snoc, init, mem_box_diff.mp hx]
  · intro y hy
    apply Subtype.ext; funext i
    simp [init, snoc]
  · intro x hx
    rw [Fin.prod_univ_castSucc, mem_box_diff.mp hx, mul_one_div]
    rfl

theorem partialValue_empty (s : Fin 0 → ℕ) (n : ℕ) : partialValue s n = 1 := by
  let x : Tuple 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  have : box 0 n = {x} := by
    ext y
    rw [mem_box, mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim ..)
  simp [partialValue, this]

theorem partialValue_zero (s : Fin (d+1) → ℕ) : partialValue s 0 = 0 := by
  simp [partialValue, box_zero]

theorem partialValue_cast {e : ℕ} (h : d = e) (s : Fin d → ℕ) :
    partialValue s = partialValue (fun i => s (Fin.cast h.symm i)) := by subst e; rfl

theorem partial_append_diff (s : List ℕ) (k n : ℕ) :
    partialValue (s ++ [k]).get (n+1) - partialValue (s ++ [k]).get n =
      partialValue s.get n / (n+1) ^ k := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_diff]
  have h' : (fun i => (s ++ [k]).get (Fin.cast h.symm i.castSucc)) = s.get := by
    funext i; simp
  rw [h']
  simp

theorem partial_append_zero (s : List ℕ) (k : ℕ) :
    partialValue (s ++ [k]).get 0 = 0 := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_zero]

/-- A block of weight k gives cumulative summation with denominator exponent k. -/
theorem f_block (w : W) {k : ℕ} (hk : k > 0) (n : ℕ) :
    f 1 ((code [k]).map aux ++ w) (n+1) =
      -(∑ i ∈ range (n+1), f 1 w i) / (n+1)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [code_singleton]
    simp [aux, f_cons, r]
  | succ k hk ih =>
    rw [show code [k+1] = false :: code [k] by
      rw [code_singleton, code_singleton, show k+1-1 = k-1+1 by omega,
        List.replicate_succ, List.cons_append]]
    rw [List.map_cons, aux, List.cons_append, f_X, ih, div_div, pow_succ, Nat.cast_add_one]

theorem partial_identity (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) (n : ℕ) :
    ∑ i ∈ range (n+1), f 1 ((code s).map aux) i = (-1)^s.length * partialValue s.get n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [show partialValue ([] : List ℕ).get n = 1 from partialValue_empty _ _]
    simp
  | append_singleton s k ih =>
    simp [or_imp, forall_and] at hs
    induction n with
    | zero =>
      rw [partial_append_zero]
      simp [code_append, code_singleton]
    | succ n hn =>
      rw [sum_range_succ, hn, code_append, List.map_append, f_block _ hs.2, ih hs.1]
      rw [show (-1 : ℝ) ^ (s ++ [k]).length = (-1)^s.length * (-1) by simp [pow_succ],
        sub_eq_iff_eq_add.mp (partial_append_diff s k n)]
      ring

end SeriesProof

open SeriesProof Filter Topology Confluence

variable {s : List ℕ}

theorem Admissible.usable (hs : Admissible s) : Usable ((code s).map aux) 1 := by
  refine .inr ⟨rfl, ?_⟩
  rw [List.head?_map]
  have := hs.code_head
  rcases h : (code s).head? with _|(_|_) <;> simp_all [aux]

theorem mzvTerm_pos (s : List ℕ) (m) : 0 < mzvTerm s m :=
  Finset.prod_pos fun _ _ => by positivity

theorem Admissible.hasSum (hs : Admissible s) :
    HasSum (mzvTerm s) ((-1)^s.length * G ((code s).map aux) 1) := by
  let S (T : Finset (Tuple s.length)) := ∑ m ∈ T, mzvTerm s m
  have hmono : Monotone S := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun m _ _ => (mzvTerm_pos s m).le)
  let w := (code s).map aux
  have hf : HasSum (f 1 w) (G w 1) := ((legal_aux (code_end s)).summable hs.usable).hasSum
  have hp : Tendsto (fun n => S (box _ n)) atTop (𝓝 ((-1)^s.length * G w 1)) := by
    refine (((hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul _).congr
      (fun n => ?_)
    dsimp only [Function.comp_apply, w]
    rw [partial_identity s hs.1, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    rfl
  change Tendsto S atTop (𝓝 _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (box s.length n)] with T hT
    exact hn.trans_le (hmono hT)
  · refine Eventually.of_forall fun T => lt_of_le_of_lt ?_ ha
    refine ge_of_tendsto hp ?_
    filter_upwards [(tendsto_box s.length).eventually (eventually_ge_atTop T)]
      with n hn using hmono hn

theorem Admissible.G_eq (hs : Admissible s) :
    G ((code s).map aux) 1 = (-1)^s.length * mzv s := by
  rw [mzv, hs.hasSum.tsum_eq, ← mul_assoc, ← mul_pow]; simp

@[simp] theorem admissible_nil : Admissible [] := by simp [Admissible]

@[simp] theorem mzv_nil : mzv [] = 1 := by
  simpa using admissible_nil.G_eq.symm

theorem Admissible.mzv_pos (hs : Admissible s) : 0 < mzv s :=
  hs.hasSum.summable.tsum_pos (fun m => (mzvTerm_pos _ m).le)
    ⟨fun i => i.val, fun _ _ h => h⟩ (mzvTerm_pos ..)

@[simp] theorem admissible_singleton {k : ℕ} : Admissible [k] ↔ 2 ≤ k := by
  simp [Admissible]; omega

theorem mzv_singleton {k : ℕ} (hk : 2 ≤ k) :
    (mzv [k] : ℂ) = riemannZeta k := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by
    rw [Complex.natCast_re]; exact_mod_cast hk), mzv, Complex.ofReal_tsum]
  let e : Tuple 1 ≃ ℕ :=
    { toFun := fun m => m.val 0
      invFun := fun n => ⟨fun _ => n, fun _ _ h => False.elim (h.ne (Subsingleton.elim ..))⟩
      left_inv := fun m => Subtype.ext (funext fun i => congrArg m.val (Subsingleton.elim ..))
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  simp [mzvTerm, e]

theorem MZVSeries.assemblyStep : MZVSeries :=
  ⟨fun _ h => h.hasSum.summable, mzv_nil, fun _ h => mzv_singleton h⟩

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
