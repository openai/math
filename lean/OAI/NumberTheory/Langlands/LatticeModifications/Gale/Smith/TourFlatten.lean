module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Smith.TourCartan

/-!
# Alignment of Smith weights

A weighted box is represented by a frame over the tag field and real
column depths. If two meromorphic frames have relative pole fee b,
flatten both sets of Smith weights to get exactly the same box;
the change in weights is O(b), zero when b is zero.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

namespace Smith
open Real Matrix

variable {K : Type} {ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

/-- Comparison of weighted boxes (via matrix-entry bounds). -/
def Reaches (a : GL ι K) (d : ι → ℝ) (c : GL ι K) (e : ι → ℝ) :=
  ∀ i j, ‖(c⁻¹ * a).val i j‖ ≤ exp (d j - e i)

def EqualBox (a : GL ι K) (d : ι → ℝ) (c : GL ι K) (e : ι → ℝ) :=
  Reaches a d c e ∧ Reaches c e a d

variable {a c g : GL ι K} {d e f : ι → ℝ}

lemma Reaches.trans [IsUltrametricDist K]
    (h : Reaches a d c e) (k : Reaches c e g f) :
    Reaches a d g f := by
  intro i j
  have q : g⁻¹ * a = g⁻¹ * c * (c⁻¹ * a) := by simp [mul_assoc]
  rw [q, Units.val_mul, mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun l _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (k i l) (h l j) (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only)

lemma EqualBox.trans [IsUltrametricDist K]
    (h : EqualBox a d c e) (k : EqualBox c e g f) :
    EqualBox a d g f :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

lemma EqualBox.symm (h : EqualBox a d c e) : EqualBox c e a d := ⟨h.2, h.1⟩

lemma Split.box (s : Split a) (D : ℝ) :
    EqualBox a (fun _ => D) s.u (fun i => D + s.q i) := by
  have he : s.u⁻¹ * a = s.d * s.v := calc
    _ = s.u⁻¹ * (s.u * s.d * s.v) := congrArg _ s.eqn
    _ = _ := by simp [mul_assoc]
  constructor
  · intro i j
    rw [he, s.left_apply, norm_mul, ← s.exp_neg_q, show D - (D + s.q i) = -s.q i by ring]
    exact mul_le_of_le_one_right (exp_pos _).le (s.right.le i j)
  · intro i j
    have he' : a⁻¹ * s.u * s.d = s.v⁻¹ := by
      apply mul_right_cancel (b := s.v)
      rw [inv_mul_cancel, mul_assoc, ← he]
      simp [mul_assoc]
    apply le_of_mul_le_mul_right _ (exp_pos (-s.q j))
    rw [← exp_add, show D + s.q j - D+-s.q j = 0 by ring, exp_zero, s.exp_neg_q,
      ← norm_mul, ← s.right_apply, he']
    exact s.right.inv.le ..

lemma EqualBox.clear {z : K} {b : ℝ} (hz : ‖z‖ = exp (-b))
    (h : c.val = z • a.val) (D : ℝ) :
    EqualBox c (fun _ => D - b) a (fun _ => D) := by
  constructor
  · intro i j
    rw [Units.val_mul, h, Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.smul_apply, smul_eq_mul, norm_mul, hz, show D - b - D = -b by ring]
    exact mul_le_of_le_one_right (exp_pos _).le (by by_cases q : i = j <;> simp [Matrix.one_apply, q])
  · intro i j
    apply le_of_mul_le_mul_left _ (exp_pos (-b))
    rw [← exp_add, show -b + (D - (D - b)) = 0 by ring, exp_zero, ← hz, ← norm_mul,
      ← smul_eq_mul, ← Matrix.smul_apply, Units.val_mul, ← Matrix.mul_smul, ← h, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
    by_cases q : i = j <;> simp [Matrix.one_apply, q]

private def pin (b d y : ℝ) := max (min y d) (y - b)

private lemma pin_diff {x y c : ℝ} (hc : 0 ≤ c) (h : y - x ≤ c) (b d : ℝ) :
    pin b d y - pin b d x ≤ c := by
  rw [sub_le_iff_le_add', pin, pin, ← max_add_add_right]
  refine max_le_max ?_ (by linarith only [h])
  rw [← min_add_add_right]
  exact min_le_min (by linarith only [h]) (by linarith only [hc])

private lemma exists_flat (b : ℝ) (hb : 0 ≤ b) (l : List ℝ) :
    ∃ F : ℝ → ℝ,
      (∀ x, x - F x ∈ Set.Icc 0 (l.length * b)) ∧
      (∀ x y, F y - F x ≤ max 0 (y - x)) ∧
      ∀ x ∈ l, ∀ y, F y - F x ≤ max 0 (y - x - b) := by
  induction l with
  | nil =>
    exact ⟨fun x => x, by simp, fun _ _ => le_max_right .., by simp⟩
  | cons z l ih =>
    obtain ⟨F, h, m, p⟩ := ih
    refine ⟨fun x => pin b (F z) (F x), ?_,
      fun x y => pin_diff (le_max_left ..) (m x y) .., ?_⟩
    · intro x
      have h1 : pin b (F z) (F x) ≤ F x := max_le (min_le_left ..) (sub_le_self _ hb)
      have h2 : F x - b ≤ pin b (F z) (F x) := le_max_right ..
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [h1, h2, (h x).1, (h x).2]
    · intro x hx y
      rcases List.mem_cons.mp hx with he | hx
      · subst x
        dsimp only
        have e : pin b (F z) (F z) = F z := by
          rw [pin, min_self, max_eq_left (sub_le_self _ hb)]
        rw [e, pin, sub_le_iff_le_add']
        have h0 := le_max_left 0 (y - z - b)
        refine max_le ((min_le_right ..).trans (le_add_of_nonneg_right h0)) ?_
        rcases le_max_iff.mp (m z y) with h' | h' <;>
          linarith only [h', hb, h0, le_max_right 0 (y - z - b)]
      · exact pin_diff (le_max_left ..) (p x hx y) ..

variable [IsUltrametricDist K]

private lemma converge (s : Split a) (t : Split c)
    {b : ℝ} (h : Fee (c⁻¹ * a) b)
    {F : ℝ → ℝ} (hp : ∀ j y, F y - F (s.q j) ≤ max 0 (y - s.q j - b))
    (D : ℝ) :
    Reaches s.u (fun j => D + F (s.q j)) t.u (fun i => D + F (t.q i)) := by
  have r : Reaches a (fun _ => b) c (fun _ => 0) :=
    fun i j => by simpa using h.1 i j
  intro i j
  rcases le_max_iff.mp (hp j (t.q i)) with h' | h'
  · exact ((t.left.inv.prod s.left).le i j).trans (one_le_exp (by linarith only [h']))
  · exact (((s.box b).2.trans r).trans (t.box 0).1 i j).trans
      (exp_le_exp.mpr (by linarith only [h']))

/-- Flatten the two sets of weights to get literally matching boxes:
collapse any pair close enough that the pole bound cannot distinguish. -/
lemma flatten (s : Split a) (t : Split c) {b : ℝ}
    (h : Fee (a⁻¹ * c) b) (hb : 0 ≤ b) :
    ∃ F : ℝ → ℝ, (∀ x, |F x - x| ≤ (2 * Fintype.card ι) * b) ∧
      ∀ D, EqualBox s.u (fun i => D + F (s.q i)) t.u (fun i => D + F (t.q i)) := by
  obtain ⟨F, hF, _, p⟩ := exists_flat b hb
    (Finset.univ.toList.map s.q ++ Finset.univ.toList.map t.q)
  refine ⟨F, fun x => ?_, fun D => ⟨?_, ?_⟩⟩
  · rw [abs_sub_comm, abs_of_nonneg (hF x).1]
    simpa [two_mul] using (hF x).2
  · have h' : Fee (c⁻¹ * a) b := by simpa using h.inv
    exact converge s t h'
      (fun j => p _ (List.mem_append_left _ (List.mem_map_of_mem (by simp)))) D
  · exact converge t s h
      (fun j => p _ (List.mem_append_right _ (List.mem_map_of_mem (by simp)))) D

end Smith

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
