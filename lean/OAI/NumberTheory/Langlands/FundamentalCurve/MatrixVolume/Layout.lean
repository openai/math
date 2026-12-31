module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Compression

/-! Sparse compression layouts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


/-- A vertex associated to one index of a smaller matrix. It carries a
coefficient and a background width. -/
structure Ticket (n : ℕ) (ι : Type) where
  tag : ι
  c : Mat n
  mass : ℝ
  w : ℝ

structure Ticket.Ok (A : StarSubalgebra ℝ (Mat n)) (t : Ticket n ι) : Prop where
  mem : t.c ∈ A
  norm : star t.c * t.c = t.mass • 1
  nonneg : 0 ≤ t.mass

def Ticket.map (f : ι → κ) (t : Ticket n ι) : Ticket n κ := {t with tag := f t.tag}

def Ticket.basic (i : ι) (c w : ℝ) : Ticket n ι := ⟨i, c • 1, c^2, w⟩

lemma Ticket.ok_basic (i : ι) (c w : ℝ) : Ticket.Ok A (.basic i c w) :=
  ⟨A.toSubmodule.smul_mem c A.one_mem, by simp [basic, sq, smul_smul], sq_nonneg _⟩

abbrev Rows (n : ℕ) (ι τ : Type) := τ → Ticket n ι

variable {σ τ' : Type} {r : Rows n ι τ} {p N : κ → ℕ}

namespace Rows

def plain (n : ℕ) (ι : Type) : Rows n ι ι :=
  fun i => .basic i 1 0

def many (N p : κ → ℕ) : Rows n κ (Copies p) :=
  fun i => .basic i.1 (Real.sqrt (N i.1))⁻¹ 1

def join (r : Rows n ι τ) (s : Rows n κ σ) : Rows n (ι ⊕ κ) (τ ⊕ σ) :=
  Sum.elim (Ticket.map Sum.inl ∘ r) (Ticket.map Sum.inr ∘ s)

def Ok (A : StarSubalgebra ℝ (Mat n)) (r : Rows n ι τ) : Prop :=
  ∀ i, Ticket.Ok A (r i)

open Classical in
def mat (a : ℝ) (r : Rows n ι τ) (D : Sq n ι) : Sq n τ :=
  of fun i j =>
    (r i).c * D (r i).tag (r j).tag * star (r j).c +
      if i = j then diagVal a (r i).w else 0

def push (r : Rows n ι τ) (x : ι → Mat n) : τ → Mat n :=
  fun i => (r i).c * x (r i).tag

lemma Ok.push (h : Ok A r) (hx : Column A x) : Column A (r.push x) :=
  fun i => A.mul_mem (h i).mem (hx _)

lemma Ok.herm (h : Ok A r) (hD : Herm A D) (a : ℝ) :
    Herm A (r.mat a D) := by
  classical
  constructor
  · ext i j : 1
    simp only [mat, conjTranspose_apply, of_apply, star_add, star_mul, star_star,
      hD.1.apply, mul_assoc]
    by_cases he : i = j
    · subst j; simp [diagVal]
    · simp [he, Ne.symm he]
  · intro i j
    apply A.add_mem (A.mul_mem (A.mul_mem (h i).mem (hD.2 ..)) (show star _ ∈ A from star_mem (h j).mem))
    split
    · exact A.toSubmodule.smul_mem _ A.one_mem
    · exact A.zero_mem

lemma mat_step (r : Rows n ι τ) (D : Sq n ι) (x) (s : ℝ) :
    r.mat a (D + s • sqr x) = r.mat a D + s • sqr (r.push x) := by
  ext i j : 1
  simp [mat, push, sqr, add_mul, mul_add, mul_assoc, add_right_comm]

@[simp] lemma mat_plain : (plain n ι).mat a D = D := by
  ext i j : 1
  simp [mat, plain, Ticket.basic, diagVal]

lemma Ok.compression [Fintype ι] (h : Ok A r) (a) :
    ∃ X, Compression A X (r.mat a) := by
  classical
  let X : Rect n τ ι := of fun i j => if j = (r i).tag then (r i).c else 0
  refine ⟨X, ?_, (fun hD => h.herm hD _), ?_⟩
  · intro i j
    rw [show X i j = if j = (r i).tag then (r i).c else 0 from rfl]
    split
    · exact (h i).mem
    · exact A.zero_mem
  · intro D E
    ext i j : 1
    simp [mat, mul_add, add_mul, mul_apply, X, apply_ite star, ite_mul, mul_ite, add_right_comm]

lemma width_entry (hn : 0 < n) (ha : a ≠ 0) {t : Ticket n ι} (h : t.Ok A) :
    a * theta (t.c * D t.tag t.tag * star t.c + diagVal a t.w) =
      t.mass * width a D t.tag + t.w := by
  rw [theta_add, mul_add, width_diag hn ha]
  unfold width theta
  rw [trace_mul_comm, ← mul_assoc, h.norm]
  simp
  ring

structure Bound (A : StarSubalgebra ℝ (Mat n)) [Fintype τ] (r : Rows n ι τ) (C : ℝ) :
    Prop where
  ok : Ok A r
  mass : ∑ i, (r i).mass ≤ C
  fee : ∑ i, ((r i).w - 1) ≤ C

variable [Fintype τ] [Fintype σ] {C C' : ℝ}

lemma bound_plain (A : StarSubalgebra ℝ (Mat n)) (ι : Type) [Fintype ι] :
    Bound A (plain n ι) (Fintype.card ι) := by
  exact ⟨fun _ => Ticket.ok_basic .., by simp [plain, Ticket.basic],
    by simp [plain, Ticket.basic]⟩

lemma bound_many (A : StarSubalgebra ℝ (Mat n)) [Fintype κ] (hp : p ≤ N) :
    Bound A (many N p) (Fintype.card κ) := by
  refine ⟨fun _ => Ticket.ok_basic .., ?_, by simp [many, Ticket.basic]⟩
  rw [Fintype.sum_sigma]
  apply le_trans (b := ∑ _ : κ, (1:ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  simp [many, Ticket.basic, inv_pow, Real.sq_sqrt]
  rcases (Nat.cast_nonneg (α := ℝ) (N i)).eq_or_lt with h|h
  · simp [← h]
  · rw [← div_eq_mul_inv, div_le_one h]
    exact_mod_cast hp i

lemma Bound.join {s : Rows n κ σ} (h : Bound A r C) (h' : Bound A s C') :
    Bound A (join r s) (C+C') := by
  constructor
  · rintro (i|i)
    · exact ⟨(h.ok i).mem,(h.ok i).norm,(h.ok i).nonneg⟩
    · exact ⟨(h'.ok i).mem,(h'.ok i).norm,(h'.ok i).nonneg⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add h.mass h'.mass
  · rw [Fintype.sum_sum_type]
    exact add_le_add h.fee h'.fee

end Rows

lemma continuous_width (a : ℝ) : Continuous (width (n := n) (ι := ι) a) := by
  unfold width theta
  fun_prop

variable [Fintype ι]

lemma bound_family {X : Type*} [SeminormedAddGroup X] [Fintype κ]
    (f : Sq n ι → κ → X) (hf : Continuous f) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ D, ‖D‖ ≤ R → ∀ i, ‖f D i‖ ≤ B := by
  obtain ⟨B,h⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max B 0, le_max_right .., fun D hd i =>
    (norm_le_pi_norm _ _).trans ((h D (by simpa)).trans (le_max_left ..))⟩

namespace Laws

variable (L : Laws A a V)
include L

lemma row_envelope (C R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {τ : Type} [Fintype τ] {r : Rows n ι τ},
      Rows.Bound A r C → ∀ {D}, ‖D‖ ≤ R → envelope a (r.mat a D) ≤ M := by
  obtain ⟨B,hB,h⟩ := bound_family _ (continuous_width (n := n) (ι := ι) a) R
  refine ⟨Real.exp (C*B+C),Real.exp_pos _,?_⟩
  intro τ _ r hr D hd
  unfold envelope
  rw [Real.exp_le_exp]
  calc
    _ ≤ ∑ i, ((r i).mass * B + ((r i).w - 1)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [width, Rows.mat, of_apply, ite_eq_left rfl,
        Rows.width_entry L.n_pos L.pos.ne' (hr.ok i), ← add_sub_assoc]
      gcongr
      · exact (hr.ok i).nonneg
      · exact (le_abs_self _).trans (h D hd _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hr.mass hB) hr.fee

lemma row_bound (C R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {τ : Type} [Fintype τ] {r : Rows n ι τ},
      Rows.Bound A r C → ∀ {D}, Herm A D → ‖D‖ ≤ R → ‖V.v (r.mat a D)‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := L.row_envelope (ι := ι) C R
  refine ⟨M,hM.le,?_⟩
  intro τ _ r hr D hd he
  rw [Real.norm_of_nonneg (L.range (hr.ok.herm hd _)).1]
  exact (L.envelope_bound (hr.ok.herm hd _)).trans (h hr he)

lemma row_lip (C R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {τ : Type} [Fintype τ] {r : Rows n ι τ},
      Rows.Bound A r C → ∀ {D E}, Herm A D → Herm A E → ‖D‖ ≤ R → ‖E‖ ≤ R →
        dist (V.v (r.mat a D)) (V.v (r.mat a E)) ≤ K * dist D E := by
  classical
  obtain ⟨M,hM,h⟩ := L.row_envelope (ι := ι) C (R + ‖(1 : Sq n ι)‖)
  obtain ⟨K,hK,h'⟩ := L.compression (ι := ι)
  refine ⟨K*M,by positivity,?_⟩
  intro τ _ r hr D E hd he hD hE
  obtain ⟨X,hx⟩ := hr.ok.compression a
  exact h' hx hd he (h hr (norm_add_le_of_le hD le_rfl)) (h hr (norm_add_le_of_le hE le_rfl))

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
