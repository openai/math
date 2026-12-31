module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Approx
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Array

/-!
# Grid of relations, reduced to individual rows and columns

Rowwise errors can be removed vertically. The witness of a vertical
error is indexed by the new edges, potentially outside the original
finite support. This enlarging of finite supports is built into our
calculus: we say a vector is a sum of elementary relations, rather
than managing intersections after enlarging the support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

open Filter

variable {V : Ac.{0}} {A B K T Y : V} {M N : Type}

/-- Fold vectors indexed by a finite set of rows into one on the grid. -/
def rows (d : Finset M) (a : M → Vec N Y A) : Vec (M × N) Y A :=
  ∑ m ∈ d, fold (fun n => (m,n)) (a m)

lemma rows_add (d : Finset M) (a b : M → Vec N Y A) :
    rows d (fun m => a m + b m) = rows d a + rows d b := by
  simp only [rows, map_add, Finset.sum_add_distrib]

lemma restrict_rows (d : Finset M) (a : M → Vec N Y A) (p : Mor B Y) :
    restrict p (rows d a) = rows d (fun m => restrict p (a m)) := by
  simp only [rows, map_sum, restrict_fold]

lemma exists_rows (v : Vec (M × N) Y A) :
    ∀ᶠ d : Finset M in atTop, ∃ a, v = rows d a := by
  classical
  induction v using Finsupp.induction_linear with
  | zero =>
    exact Eventually.of_forall fun d => ⟨fun _ => 0, by simp [rows]⟩
  | add _ _ h g =>
    filter_upwards [h,g] with d ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_, by rw [ha, hb, ← rows_add]⟩
  | single i f =>
    obtain ⟨m,n⟩ := i
    filter_upwards [eventually_ge_atTop ({m} : Finset M)] with d h
    have hd : m ∈ d := h (by simp)
    refine ⟨fun j => if j = m then Finsupp.single n f else 0, ?_⟩
    rw [rows, Finset.sum_eq_single m]
    · simp
    · intro j _ ne
      simp [ne]
    · exact fun h => (h hd).elim

variable [Abel V] [Measured V] {s : Stencil A M} {r : M → Mor A B} (g : N → Mor A T)
  {d : Finset M} {u : M → Mor K A}

/-- A vertical relation put in many columns at once. -/
lemma vertical (h : Solved s r) (e : ∑ m ∈ d, u m ≫ₐ r m = 0) (w : Vec N Y K) :
    Almost (s.attach g) (rows d (fun m => send (u m) w)) := by
  induction w using Finsupp.induction_linear with
  | zero =>
    simpa only [rows, map_zero, Finset.sum_const_zero] using
      (Almost.zero : Almost (s.attach g) (0 : Vec _ Y A))
  | add _ _ a b =>
    simp only [map_add, rows_add]
    exact a.add b
  | single n f =>
    let v : Vec M Y A := ∑ m ∈ d, Finsupp.single m (f ≫ₐ u m)
    have t : dot r v = 0 := by
      simp only [v, map_sum, dot_single, Mor.seq_assoc, ← Mor.seq_sum, e, Mor.seq_zero]
    have c := h.column g n t
    simpa only [rows, send_single, v, map_sum, fold_single] using c

/-- If the rows of a vector become elementary on subtracting vertical
errors as above, we get an approximate certificate. -/
lemma unbraid (h : Solved s r) (e : ∑ m ∈ d, u m ≫ₐ r m = 0)
    (w : Vec N Y K) (a : M → Vec N Y A)
    (eq : ∀ m ∈ d, dot g (a m) = dot g (send (u m) w)) :
    Almost (s.attach g) (rows d a) := by
  let b := fun m => send (u m) w
  rw [show a = fun m => (a m - b m) + b m from funext fun m => (sub_add_cancel _ _).symm,
    rows_add]
  refine Almost.add ?_ (vertical g h e w)
  unfold rows
  refine Almost.sum _ _ (fun m hm => Basic.almost ⟨.inr m, a m - b m, ?_, rfl⟩)
  change dot g _ = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (eq m hm)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
