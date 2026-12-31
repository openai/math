module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dimension
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Boundary
public import OAI.NumberTheory.Langlands.FlagShape.Level

/-!
# Mosaic split indices

Indices for the split flags yield indices for the lattice path.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FlagShape

variable {n : ℕ} {E : Type} {w : List (Step n E)}

namespace Polygon

variable (b : Polygon w)

variable (l : Level b.wt (Fin n)) (i : b.Edge)

lemma active_level (j : Fin n) : b.Active (l.level j) := by
  by_contra h
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty {k // l.level k = l.level j} from
    ⟨⟨j, rfl⟩⟩)
  rw [l.card, b.wt_other h] at hpos
  exact Nat.lt_irrefl _ hpos

/-- Subset selected by this step or its reverse (valid cardinality if active). -/
def selected : Finset (Fin n) :=
  let s := Finset.univ.filter (fun j => l.level j = i)
  if (b.step i).down then s else sᶜ

lemma selected_card (hi : b.Active i) :
    (b.selected l i).card = (w.get (b.edge i)).rank := by
  rw [← step_rank, selected]
  split
  · rename_i hd
    rw [← b.wt_down hi hd, ← l.card, Fintype.card_subtype]
  · rename_i hd
    rw [Finset.card_compl, Fintype.card_fin, ← Fintype.card_subtype, l.card,
      b.wt_up hi (by simpa using hd), Nat.sub_sub_self (b.step i).rank_le]

lemma mem_selected (j : Fin n) :
    j ∈ b.selected l i ↔ ((b.step i).down = true ↔ l.level j = i) := by
  rw [selected]; cases (b.step i).down <;> simp

end Polygon

namespace Mosaic

variable (a : Mosaic w)

/-- Split mosaic flag indices. -/
abbrev Levels := ∀ b : a.Block, Level b.val.wt (Fin n)

lemma nonempty_levels : Nonempty a.Levels :=
  ⟨fun b => Level.ofCardEq _ ((Fintype.card_fin n).trans (a.total _ b.property).symm)⟩

/-- Chain indices of split mosaic flags. -/
def idxs (l : a.Levels) : Step.Idxs w := fun i => by
  let x := a.activeEquiv.symm i
  refine ⟨x.1.val.selected (l x.1) x.2.val, ?_⟩
  rw [Polygon.selected_card _ _ _ x.2.property,
    show x.1.val.edge x.2.val = i from a.activeEquiv.apply_symm_apply _]

lemma idxs_edge (l : a.Levels) (b : a.Block) (i : b.val.Edge) (hi : b.val.Active i) :
    (a.idxs l (b.val.edge i)).val = b.val.selected (l b) i :=
  congrArg (fun x : a.Active => x.1.val.selected (l x.1) x.2.val)
    (a.activeEquiv.symm_apply_apply ⟨b,i,hi⟩)

lemma mem_idxs_edge (l : a.Levels) (b : a.Block) (i : b.val.Edge) (hi : b.val.Active i)
    (j : Fin n) :
    j ∈ (a.idxs l (b.val.edge i)).val ↔
      ((b.val.step i).down = true ↔ (l b).level j = i) := by
  rw [a.idxs_edge l b i hi, Polygon.mem_selected]

lemma idxs_injective : Function.Injective a.idxs := by
  intro l l' e
  funext b
  refine Level.ext (funext fun j => ?_)
  have ha := b.val.active_level (l b) j
  have h := a.mem_idxs_edge l b _ ha j
  rw [e, a.mem_idxs_edge l' b _ ha] at h
  symm
  cases d : (b.val.step ((l b).level j)).down <;> simpa [d] using h

end Mosaic

namespace Step

open Classical in
/-- Exponent change in one step, given the selected subset. -/
def delta (s : Step n E) (I : Finset (Fin n)) (e : E) (j : Fin n) : ℤ :=
  if s.factor = e ∧ j ∈ I then
    if s.down then 1 else -1
  else 0

lemma delta_rev (s : Step n E) (I : Finset (Fin n)) (e : E) (j : Fin n) :
    s.rev.delta I e j = -s.delta I e j := by
  unfold delta
  rw [rev_factor, rev_down]
  split
  · cases s.down <;> simp
  · simp

/-- d gives vertex exponents for the fixed path indexed by x. -/
structure Idxs.Exponents (x : Idxs w) (d : Fin (w.length+1) → E → Fin n → ℤ) : Prop where
  zero (e j) : d 0 e j = 0
  succ (i : Fin w.length) (e j) : d i.succ e j = d i.castSucc e j +
    (w.get i).delta (x i).val e j

namespace Idxs

lemma exists_exponents (x : Idxs w) : ∃ d, x.Exponents d :=
  ⟨fun v e j => Fin.partialSum (fun i => (w.get i).delta (x i).val e j) v,
    fun _ _ => Fin.partialSum_zero _, fun _ _ _ => Fin.partialSum_succ ..⟩

lemma Exponents.step {x : Idxs w} {d} (h : x.Exponents d) (b : Polygon w) (i : b.Edge)
    (e : E) (j : Fin n) :
    d (b.vertex i.succ) e j = d (b.vertex i.castSucc) e j +
      (b.step i).delta (x (b.edge i)).val e j := by
  rw [b.vertex_succ, b.vertex_castSucc, Polygon.step]
  split
  · rw [h.succ]
  · rw [h.succ, delta_rev]; omega

end Idxs
end Step

namespace Mosaic

variable (a : Mosaic w) (l : a.Levels)

lemma delta_edge (b : a.Block) (i : b.val.Edge) (j : Fin n) :
    (b.val.step i).delta (a.idxs l (b.val.edge i)).val b.val.factor j =
      (if (l b).level j = i then 1 else 0) - b.val.correction i := by
  classical
  unfold Step.delta
  by_cases h : (b.val.step i).factor = b.val.factor
  · simp only [h, true_and, a.mem_idxs_edge l b i h]
    cases hd : (b.val.step i).down
    · rw [b.val.correction_up h hd]
      by_cases he : (l b).level j = i <;> simp [he]
    · rw [b.val.correction_down hd]
      simp
  · have he : (l b).level j ≠ i := by
      rintro rfl
      exact h (b.val.active_level (l b) j)
    rw [ite_eq_right (h ∘ And.left), ite_eq_right he, b.val.correction_other h, sub_zero]

variable {d : Fin (w.length+1) → E → Fin n → ℤ} (hd : (a.idxs l).Exponents d)
include hd

lemma vertex_exp (b : a.Block) (v : b.val.Vertex) (j : Fin n) :
    d (b.val.vertex v) b.val.factor j = d (b.val.vertex 0) b.val.factor j -
      b.val.offset v + (if ((l b).level j).val < v.val then 1 else 0) := by
  induction v using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [hd.step, ih, delta_edge, Polygon.offset_succ, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega

lemma boundary_exp (e : E) (v : Fin (w.length+1)) (h : a.Boundary e v) (j : Fin n) :
    d v e j = exponent w e v := by
  refine a.boundary_induction (P := fun e v => d v e j = exponent w e v)
    ?_ ?_ ?_ _ _ h
  · intro e; rw [hd.zero, exponent_zero]
  · intro e i ne ih
    rw [hd.succ, ih, exponent_idle ne, Step.delta, ite_eq_right (ne ∘ And.left), add_zero]
  · intro b hb
    have hv : d (b.vertex (Fin.last _)) b.factor j =
        d (b.vertex 0) b.factor j - b.offset (Fin.last _) + 1 := by
      simpa only [Fin.val_last, Fin.is_lt, ↓reduceIte] using
        a.vertex_exp l hd ⟨b,hb⟩ (Fin.last _) j
    rw [hv, a.exponent_vertex_last hb]
    omega

lemma last_exp (e : E) (j : Fin n) : d (Fin.last _) e j = 0 := by
  rw [a.boundary_exp l hd _ _ (a.boundary_last e), a.exponent_last]

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
