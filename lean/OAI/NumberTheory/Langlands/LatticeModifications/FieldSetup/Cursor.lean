module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.After

/-!
# Which two vertices to use at a log frequency

The criterion `Cursor.Read` easily survives recuts, jitter and clock-wall limits.
Take the closed range of allowed clocks (non-strict inequalities everywhere).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit

namespace Cursor

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  (A : Arrangement S.n S.Emb S.Leg)

/-- Two position indices and a common turn. -/
abbrev Loc := ℤ × A.profile.Vertex × A.profile.Vertex

open Classical in
/-- Indicator vector to vertex. Uses a fallback for non-monotone vectors. -/
def vertex (P : S.Leg → Prop) : A.profile.Vertex :=
  if h : ∃ i : A.profile.Vertex, ∀ j, (j.val < i.val ↔ P (A.legEquiv j)) then
    h.choose else 0

lemma before_vertex {P : S.Leg → Prop}
    (hP : Antitone fun j ↦ P (A.legEquiv j))
    (j : A.profile.Leg) :
    j.val < (vertex A P).val ↔ P (A.legEquiv j) := by
  unfold vertex
  split
  · rename_i h; exact h.choose_spec _
  rename_i h
  classical
  exfalso; apply h
  by_cases hx : ∃ j, ¬ P (A.legEquiv j)
  · obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {j | ¬ P (A.legEquiv j)} hx
    refine ⟨i.castSucc, fun j ↦ ?_⟩
    constructor
    · exact fun lt ↦ of_not_not (fun h' ↦ hmin _ h' lt)
    · intro h'
      change j < i
      exact lt_of_not_ge (fun hij ↦ hi (hP hij h'))
  · push Not at hx
    exact ⟨Fin.last _, fun j ↦ iff_of_true j.isLt (hx j)⟩

variable (p : ℕ) [Fact p.Prime] (d : S.Dial)

/-- Left end of an admissible cut period (at strict clocks). -/
def base : ℝ := sInf (Set.range d.t₁)

def main (u : ℝ) : Loc A :=
  let k := after p (base d) u
  (k, vertex A (fun i ↦ after p (d.std A.step i) u ≤ k),
      vertex A (fun i ↦ after p (d.dual A.step i) u ≤ k))

def aux (i : S.clock.Aux) (u : ℝ) : ℤ × Bool :=
  let k := after p (d.a₁ i) u
  (k, decide (k < after p (d.a₂ i) u))

lemma step_main (j : ℝ) :
    StepOn (fun u ↦ main A p d (u+j)) (slit p) := by
  let both (u : ℝ) (i : S.Leg) :=
    (after p (d.std A.step i) u, after p (d.dual A.step i) u)
  have hb : StepOn (fun u ↦ both (u+j)) (slit p) :=
    StepOn.pi (fun _ ↦ (step_after_add ..).pair (step_after_add ..))
  exact (step_after_add p (base d) j).map₂ hb (fun k f ↦
    (k, vertex A (fun i ↦ (f i).1 ≤ k), vertex A (fun i ↦ (f i).2 ≤ k)))

lemma step_aux (i : S.clock.Aux) (j : ℝ) :
    StepOn (fun u ↦ aux p d i (u+j)) (slit p) :=
  (step_after_add p (d.a₁ i) j).map₂ (step_after_add p (d.a₂ i) j)
    (fun k m ↦ (k, decide (k < m)))

lemma main_turn (u : ℝ) (k : ℤ) :
    main A p d (u + k * logP p) =
      ((main A p d u).1 - k, (main A p d u).2) := by
  simp [main, after_turn']

lemma aux_turn (i : S.clock.Aux) (u : ℝ) (k : ℤ) :
    aux p d i (u + k * logP p) =
      ((aux p d i u).1 - k, (aux p d i u).2) := by
  simp [aux, after_turn']

/-- The conditions needed for the vertex reading (not for scalar jumps).
They suffice even at degeneracies. -/
structure Ready : Prop where
  leg (i) : d.t₁ i ≤ d.t₃ i
  order : A.order.Pairwise (fun i j ↦ d.t₃ i ≤ d.t₁ j)
  spread (i j) : d.t₃ i ≤ d.t₁ j + logP p
  aux (i) : d.a₁ i ≤ d.a₂ i ∧ d.a₂ i ≤ d.a₁ i + logP p

/-- At the vertex with precisely those legs passed. -/
def At (t : S.Leg → ℝ) (u : ℝ) (k : ℤ) (i : A.profile.Vertex) : Prop :=
  ∀ j, after p (t (A.legEquiv j)) u = if j.val < i.val then k else k + 1

structure Read (u : ℝ) (z : Loc A) : Prop where
  std : At A p (d.std A.step) u z.1 z.2.1
  dual : At A p (d.dual A.step) u z.1 z.2.2

variable {A p d}

omit [Fact p.Prime] in
lemma Ready.span (h : Ready A p d) (i : S.Leg) :
    base d ≤ d.t₁ i ∧ d.t₃ i ≤ base d + logP p := by
  constructor
  · exact csInf_le (Set.finite_range d.t₁).bddBelow ⟨i, rfl⟩
  · rw [← sub_le_iff_le_add]
    refine le_csInf ⟨_, i, rfl⟩ ?_
    rintro _ ⟨j,rfl⟩
    exact sub_le_iff_le_add.mpr (h.spread i j)

lemma Ready.at_vertex (h : Ready A p d) {t : S.Leg → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (d.t₁ i) (d.t₃ i)) (u : ℝ) :
    At A p t u (after p (base d) u)
      (vertex A (fun i ↦ after p (t i) u ≤ after p (base d) u)) := by
  intro j
  have hh := before_vertex A (P := fun i ↦ after p (t i) u ≤ after p (base d) u) ?_ j
  · have hlo := after_mono p (u := u)
      ((h.span (A.legEquiv j)).1.trans (ht _).1)
    have hhi := after_mono p (u := u)
      ((ht (A.legEquiv j)).2.trans (h.span _).2)
    have ht := after_turn p (base d) u 1
    simp only [Int.cast_one, one_mul] at ht
    omega
  · intro i k hik
    obtain rfl | hik := hik.eq_or_lt
    · exact le_rfl
    intro hk
    refine le_trans (after_mono _ ?_) hk
    exact (ht _).2.trans (((A.order_pairwise _).mp h.order _ _ hik).trans (ht _).1)

lemma Ready.read (h : Ready A p d) (u : ℝ) : Read A p d u (main A p d u) := by
  constructor
  · exact h.at_vertex (t := d.std A.step) (fun i ↦ by
      unfold Dial.std; split <;> simp [h.leg]) u
  · exact h.at_vertex (t := d.dual A.step) (fun i ↦ by
      unfold Dial.dual; split <;> simp [h.leg]) u

lemma Ready.read_aux (h : Ready A p d) (u : ℝ) (i : S.clock.Aux) :
    after p (d.a₂ i) u - after p (d.a₁ i) u =
      if (Cursor.aux p d i u).2 then 1 else 0 := by
  have hlo := after_mono p (u := u) (h.aux i).1
  have hhi := after_mono p (u := u) (h.aux i).2
  have ht := after_turn p (d.a₁ i) u 1
  simp only [Int.cast_one, one_mul] at ht
  simp only [Cursor.aux, decide_eq_true_eq]
  omega

omit [Fact p.Prime] in
lemma vertex_ext {i j : A.profile.Vertex}
    (h : ∀ k : A.profile.Leg, k.val < i.val ↔ k.val < j.val) : i = j := by
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact ((lt_irrefl _) ((h ⟨i.val, by omega⟩).mpr h')).elim
  · exact Fin.ext h'
  · exact ((lt_irrefl _) ((h ⟨j.val, by omega⟩).mp h')).elim

namespace At

variable {t : S.Leg → ℝ} {u : ℝ} {k k' : ℤ} {i j : A.profile.Vertex}

lemma uniq (h : At A p t u k i) (h' : At A p t u k j) :
    i = j := by
  refine vertex_ext (fun l ↦ ?_)
  specialize h l
  specialize h' l
  omega

lemma eq_zero_last (h : At A p t u k i) (h' : At A p t u k' j)
    (hlt : k < k') :
    i = 0 ∧ j = Fin.last _ := by
  constructor <;> refine vertex_ext (fun l ↦ ?_) <;> specialize h l <;> specialize h' l
  · simp; omega
  · rw [Fin.val_last]; omega

lemma eq_flight {α : Sort*} (y : ℤ → A.profile.Vertex → α)
    (hy : ∀ n, y n 0 = y (n+1) (Fin.last _))
    (h : At A p t u k i) (h' : At A p t u k' j) :
    y k i = y k' j := by
  wlog hle : k ≤ k' generalizing k i k' j
  · exact (this h' h (le_of_not_ge hle)).symm
  obtain rfl | hlt := hle.eq_or_lt
  · rw [h.uniq h']
  obtain ⟨rfl,rfl⟩ := h.eq_zero_last h' hlt
  by_cases hk : k' = k + 1
  · rw [hk]; exact hy k
  have hz : (0 : A.profile.Vertex) = Fin.last _ := by
    refine vertex_ext fun l ↦ ?_
    specialize h l
    specialize h' l
    omega
  rw [← hz] at hy ⊢
  exact (Int.inductionOn' (motive := fun a ↦ y k 0 = y a 0) k' k rfl
    (fun i _ ih ↦ ih.trans (hy i))
    (fun i _ ih ↦ ih.trans (by simpa using (hy (i-1)).symm)))

end At
end Cursor
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
