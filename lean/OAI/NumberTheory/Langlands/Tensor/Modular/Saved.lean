module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Normal
public import OAI.NumberTheory.Langlands.Tensor.Modular.Pad
public import OAI.NumberTheory.Langlands.Tensor.SpectrumAPI

/-!
# Paying ordinary cost

`Saved x y r` when we have an ordinary restriction
demand x ← supply y times diagonal, cost r bits (on diagonal size).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {X K α β : Type} [Field K] [Finite X] [Nonempty X]

def Saved (x y : Test X K) (r : ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) ≤ (2 : ℝ)^r ∧ Test.Restricts .trivial ((m : Test X K) * y) x

variable {x y z w : Test X K} {r s : ℝ}

namespace Saved

theorem of_restricts (h : Test.Restricts .trivial y x) : Saved x y 0 :=
  ⟨1, by simp, by simpa⟩

theorem refl (x : Test X K) : Saved x x 0 := of_restricts (.refl _)

theorem mono (h : Saved x y r) (le : r ≤ s) : Saved x y s := by
  obtain ⟨m, hr, h⟩ := h
  exact ⟨m, hr.trans (two_pow_mono le), h⟩

theorem cast (m : ℕ) (le : (m : ℝ) ≤ (2 : ℝ)^r) : Saved ((m : Test X K) * y) y r :=
  ⟨_, le, .refl _⟩

theorem zero (y : Test X K) (r : ℝ) : Saved 0 y r :=
  ⟨0, by simp; positivity, restricts_zero _⟩

theorem of_right_zero (h : Saved x 0 r) : x = 0 := by
  obtain ⟨_, _, h⟩ := h
  exact eq_zero_of_restricts h (mul_zero _)

theorem left (h : Saved x y r) (k : Test.Restricts .trivial x z) : Saved z y r := by
  obtain ⟨m, hr, h⟩ := h
  exact ⟨_, hr, h.trans k⟩

theorem right (h : Saved x y r) (k : Test.Restricts .trivial z y) : Saved x z r := by
  obtain ⟨m, hr, h⟩ := h
  exact ⟨_, hr, (k.mul_left _).trans h⟩

private theorem count_mul {m n : ℕ} (hr : (m : ℝ) ≤ (2 : ℝ)^r)
    (hs : (n : ℝ) ≤ (2 : ℝ)^s) : ((m*n : ℕ) : ℝ) ≤ 2^(r+s) := by
  rw [Nat.cast_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul hr hs (by positivity) (by positivity)

theorem trans (h : Saved x y r) (k : Saved y z s) : Saved x z (r+s) := by
  obtain ⟨m, hr, h⟩ := h
  obtain ⟨n, hs, k⟩ := k
  exact ⟨_, count_mul hr hs, by rw [Nat.cast_mul, mul_assoc]; exact (k.mul_left _).trans h⟩

theorem mul (h : Saved x y r) (k : Saved z w s) : Saved (x*z) (y*w) (r+s) := by
  obtain ⟨m, hr, h⟩ := h
  obtain ⟨n, hs, k⟩ := k
  exact ⟨_, count_mul hr hs, by rw [Nat.cast_mul, mul_mul_mul_comm]; exact h.mul k⟩

theorem pow (h : Saved x y r) (n : ℕ) : Saved (x^n) (y^n) (r*n) := by
  induction n with
  | zero => simpa using refl (1 : Test X K)
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_add_one]
    exact ih.mul h

end Saved

section Add

variable [SpectrumAPI]

theorem restricts_add (h : Test.Restricts .trivial x y) (k : Test.Restricts .trivial z w) :
    Test.Restricts .trivial (x+z) (y+w) := by
  apply Test.Restricts.trans (SpectrumAPI.ordinary_rules.add h z)
  rw [add_comm y, add_comm y w]
  exact SpectrumAPI.ordinary_rules.add k _

theorem Equi.add (h : Equi x y) (k : Equi z w) : Equi (x+z) (y+w) :=
  ⟨restricts_add h.fwd k.fwd, restricts_add h.bwd k.bwd⟩

private theorem restricts_cast {m n : ℕ} (le : m ≤ n) :
    Test.Restricts .trivial (n : Test X K) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using restricts_add (.refl (m : Test X K)) (restricts_zero k)

theorem Saved.add (h : Saved x y r) (k : Saved z w r) :
    Saved (x+z) (y+w) r := by
  obtain ⟨m, hr, h⟩ := h
  obtain ⟨n, hs, k⟩ := k
  refine ⟨max m n, by simpa using max_le hr hs, ?_⟩
  rw [mul_add]
  exact restricts_add
    (((restricts_cast (le_max_left m n)).mul_right _).trans h)
    (((restricts_cast (le_max_right m n)).mul_right _).trans k)

end Add

variable [Finite α] {A : Format X α}

/-- Sum individual ordinary restrictions, charging by summand count. -/
theorem Saved.sum {ι} [Fintype ι] {f : ι → α → K}
    (full : A.IsFull) (h : ∀ i, Test.Restricts .trivial y (Test.mk A (f i))) (le : Fits ι r) :
    Saved (Test.mk A (∑ i, f i)) y r := by
  induction y using Test.ind with
  | @h β _ B u =>
    let := Fintype.ofFinite X
    let := Fintype.ofFinite β
    choose g hg using fun i => (h i).gates
    let I : Format X ι := .diag Finset.univ Finset.univ_nonempty
    let k : Gates (I.prod B) A K := {
      val x a b := g b.1 x a b.2
      respects := by
        rintro x a a' ⟨i, b⟩ ⟨j, b'⟩ ha hb
        have : i = j := hb.1 (Finset.mem_univ x)
        subst j
        exact (g i).respects ha hb.2 }
    let d : ι → K := fun _ => 1
    have eq : k.apply (outer d u) = ∑ i, f i := by
      funext a
      simp only [← hg, Gates.apply, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
        Gates.coeff, Finset.sum_apply, outer, d, one_mul, k]
    refine ⟨Nat.card ι, le, ?_⟩
    have ediag : Test.mk I d = Nat.card ι := Test.mk_diag _ _ Finset.mem_univ
    rw [← ediag, Test.mk_mul, ← eq]
    exact k.restricts full _

theorem Rank.saved [Finite β] {t : α → K} {B : Format X β} {u : β → K}
    (h : Rank A t B u r) (full : A.IsFull) :
    Saved (Test.mk A t) (Test.mk B u) r := by
  obtain ⟨ι, _, g, z, hr, _, rfl⟩ := h
  exact .sum full (fun i => ((g i).restricts full u).trans (scale_restricts ..)) hr

theorem saved_any (x : Test X K) (hy : y ≠ 0) : ∃ r, 0 ≤ r ∧ Saved x y r := by
  obtain ⟨β, _, B, full, t, rfl⟩ := x.exists_full
  obtain ⟨γ, _, C, _, u, rfl⟩ := y.exists_full
  obtain ⟨r, hr, size⟩ := exists_fits β
  exact ⟨r, hr, (Rank.any (mt Test.mk_eq_zero.mpr hy) size).saved full⟩

end OAI.NumberTheory.Langlands.Tensor.Modular

/-!
## From exact restrictions to Cheap

The digit expansion of gates means we pay no asymptotic Boolean cost
for the choice of gates.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Modular

open Filter

variable {X α β γ K : Type} [Field K] [Finite β]
  {A : Format X α} {B : Format X β} {C : Format X γ}
  {t : α → K} {u : β → K} {v : γ → K} {b r : ℝ}

/-- Consume an extra tensor, paying for each row. -/
theorem Rank.consume [Finite γ]
    (h : Rank A t (C.prod B) (outer v u) r) (size : Fits γ b) :
    Rank A t B u (r+b) := by
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  obtain ⟨ι, _, g, z, hr, hg, rfl⟩ := h
  let k (p : ι × γ) : Gates B A K := {
    val x a j := g p.1 x a (p.2, j)
    respects := by
      intro x a a' j j' ha hj
      exact (g _).respects ha ⟨C.eqAt_refl x _, hj⟩ }
  refine ⟨ι × γ, inferInstance, k, fun p => z p.1 * v p.2, hr.prod size,
    fun p x a j => hg .., ?_⟩
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Gates.apply, outer,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.mul_sum, Gates.coeff, k]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

variable [Finite X] [Nonempty X] [Finite α] [NumberField K]

theorem Saved.cheap (h : Saved (Test.mk A t) (Test.mk B u) b) (le : b < r) :
    Cheap A t B u r := by
  let := Fintype.ofFinite X
  obtain ⟨m, hb, h⟩ := h
  rw [Test.cast_def Finset.univ Finset.univ_nonempty Finset.mem_univ m, Test.mk_mul] at h
  obtain ⟨g, rfl⟩ := h.gates
  have fit : Fits (Fin m) b := by rwa [Fits, Nat.card_fin]
  filter_upwards [rank_of_gate g (sub_pos.mpr le) (u := outer (fun _ => 1) u)] with n hn
  have ok := hn.reindex .refl (.interchange ..)
  simpa only [← add_mul, sub_add_cancel] using ok.consume (fit.pow n)

end OAI.NumberTheory.Langlands.Tensor.Modular
