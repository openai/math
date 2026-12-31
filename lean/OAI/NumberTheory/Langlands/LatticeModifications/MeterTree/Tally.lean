module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig

/-!
# Bellman accumulation along meter paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

open Hasse

variable {b n : ℕ}

/-- Word of transitions since last reset (a reset follows the final carry). -/
def lineage : List (Option (Fin (2*b))) → Word b
  | [] => []
  | none :: _ => []
  | some j :: w => j :: lineage w

lemma lineage_length (w : List (Option (Fin (2*b)))) :
    (lineage w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    cases i <;> simp [lineage, ih]

@[simp] lemma lineage_map_some (w : Word b) : lineage (w.map some) = w := by
  induction w <;> simp [lineage, *]

/-- Reads for a signature. -/
def Tape.read (s : Sig b n) : Tape b ℕ :=
  fun w j => s.dim (j :: lineage w)

/-- Record any quantity by slot at each signature state. -/
def Tape.write {A : Type} (s : Sig b n) (f : s.State → Fin (2*b) → A) : Tape b A :=
  fun w j => f (s.run (lineage w)) j

lemma read_eq_write (s : Sig b n) :
    Tape.read s = Tape.write s (fun i j => s.rank (s.go i j)) := by
  funext w j
  simp only [Tape.read, Tape.write]
  rw [← s.run_cons]
  rfl

def fringe (s : Sig b n) (g : s.State → ℝ) (L : ℕ) : ℝ :=
  ∑ w : List.Vector (Option (Fin (2*b))) L, g (s.run (lineage w.val))

def morePath (α : Type) (L : ℕ) : List.Vector α L × α ≃ List.Vector α (L+1) where
  toFun x := .cons x.2 x.1
  invFun x := (x.tail, x.head)
  left_inv x := by simp
  right_inv x := x.cons_head_tail

lemma fringe_succ (s : Sig b n) (g : s.State → ℝ) (L : ℕ) :
    fringe s g (L+1) =
      fringe s (fun i => g ⊤ + ∑ j, g (s.go i j)) L := by
  unfold fringe
  rw [← Equiv.sum_comp (morePath _ _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Fintype.sum_option]
  change g (s.run []) + ∑ j, g (s.run (j :: lineage w.val)) = _
  simp

lemma fringe_zero (s : Sig b n) (g : s.State → ℝ) : fringe s g 0 = g ⊤ := by
  unfold fringe
  rw [Finset.sum_eq_single List.Vector.nil]
  · rfl
  · intro w _ hw
    exact (hw (Subsingleton.elim ..)).elim
  · simp

lemma fringe_bound (s : Sig b n) (g : s.State → ℝ) {M : ℝ}
    (hl : ∀ i, 0 ≤ g i) (hu : ∀ i, g i ≤ M) (L : ℕ) :
    0 ≤ fringe s g L ∧ fringe s g L ≤ (2*(b:ℝ)+1)^L * M := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => hl _)
  refine (Finset.sum_le_sum (fun _ _ => hu _)).trans ?_
  simp

/-- Bellman accounting through the truncated tree (including carry resets). -/
lemma tally_add_fringe (s : Sig b n) (q : ℝ) (f : s.State → Fin (2*b) → ℝ)
    (g : s.State → ℝ)
    (h : ∀ i, g i = (∑ j, f i j) + q⁻¹ * (g ⊤ + ∑ j, g (s.go i j))) (L : ℕ) :
    tally q L (Tape.write s f) + q⁻¹ ^ L * fringe s g L = g ⊤ := by
  induction L with
  | zero => simp [tally, fringe_zero]
  | succ L ih =>
    rw [tally, Fin.sum_univ_castSucc, pow_succ, fringe_succ]
    change (tally q L (Tape.write s f) + q⁻¹ ^ L * _) + _ = _
    refine Eq.trans ?_ ih
    rw [add_assoc, mul_assoc, ←mul_add]
    refine congrArg (fun z => _ + q⁻¹ ^ L * z) ?_
    change fringe s (fun i => ∑ j, f i j) L + _ = _
    unfold fringe
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => (h _).symm

lemma tally_error (s : Sig b n) (q : ℝ) (hq : 0 ≤ q) (f : s.State → Fin (2*b) → ℝ)
    (g : s.State → ℝ)
    (h : ∀ i, g i = (∑ j, f i j) + q⁻¹ * (g ⊤ + ∑ j, g (s.go i j)))
    {M : ℝ} (hl : ∀ i, 0 ≤ g i) (hu : ∀ i, g i ≤ M) (L : ℕ) :
    0 ≤ g ⊤ - tally q L (Tape.write s f) ∧
    g ⊤ - tally q L (Tape.write s f) ≤ (q⁻¹ * (2*b + 1))^L * M := by
  rw [←tally_add_fringe s q f g h L, add_sub_cancel_left]
  obtain ⟨hlo, hhi⟩ := fringe_bound s g hl hu L
  have hq' := pow_nonneg (inv_nonneg.mpr hq) L
  rw [mul_pow, mul_assoc]
  exact ⟨mul_nonneg hq' hlo, mul_le_mul_of_nonneg_left hhi hq'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

