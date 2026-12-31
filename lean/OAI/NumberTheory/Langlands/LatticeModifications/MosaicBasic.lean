module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicDefs

/-! # Mosaic and polygon indexing -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} {w : List (Step n E)}

namespace Polygon

variable (b : Polygon w)

lemma len_pos : 0 < b.len := by unfold len; exact Nat.sub_pos_of_lt b.lt

lemma edge_val (i : b.Edge) :
    (b.edge i).val =
      if b.forward then b.lo.val + i.val else b.hi.val - (i.val + 1) := rfl

lemma vertex_val (i : b.Vertex) :
    (b.vertex i).val = if b.forward then b.lo.val + i.val else b.hi.val - i.val := rfl

lemma edge_injective : Function.Injective b.edge := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [edge_val, edge_val] at h'
  have len : b.len = b.hi.val - b.lo.val := rfl
  apply Fin.ext
  have := b.lt
  split at h' <;> omega

lemma vertex_injective : Function.Injective b.vertex := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [vertex_val, vertex_val] at h'
  have len : b.len = b.hi.val - b.lo.val := rfl
  apply Fin.ext
  have := b.lt
  split at h' <;> omega

lemma vertex_zero :
    b.vertex 0 = if b.forward then b.lo else b.hi := by
  ext
  rw [vertex_val]
  split <;> simp

lemma vertex_last :
    b.vertex (Fin.last b.len) = if b.forward then b.hi else b.lo := by
  ext
  rw [vertex_val, Fin.val_last]
  unfold len
  have := b.lt
  split <;> omega

lemma vertex_castSucc (i : b.Edge) :
    b.vertex i.castSucc =
      if b.forward then (b.edge i).castSucc else (b.edge i).succ := by
  apply Fin.ext
  cases d : b.forward <;>
    simp [vertex_val, edge_val, d]
  have len : b.len = b.hi.val - b.lo.val := rfl
  omega

lemma vertex_succ (i : b.Edge) :
    b.vertex i.succ =
      if b.forward then (b.edge i).succ else (b.edge i).castSucc := by
  apply Fin.ext
  cases d : b.forward <;> simp [vertex_val, edge_val, d, Nat.add_assoc]

lemma holds_val (i : Fin w.length) :
    b.Holds i ↔ b.lo.val ≤ i.val ∧ i.val < b.hi.val := Iff.rfl

lemma holds_edge (i : b.Edge) : b.Holds (b.edge i) := by
  have len : b.len = b.hi.val - b.lo.val := rfl
  have h := b.edge_val i
  rw [holds_val]
  split at h <;> omega

lemma vertex_bounds (i : b.Vertex) :
    b.lo ≤ b.vertex i ∧ b.vertex i ≤ b.hi := by
  have len : b.len = b.hi.val - b.lo.val := rfl
  have h := b.vertex_val i
  have := b.lt
  split at h <;> omega

lemma exists_edge {i : Fin w.length} (h : b.Holds i) :
    ∃ j, b.edge j = i := by
  rw [holds_val] at h
  refine ⟨⟨if b.forward then i.val - b.lo.val else b.hi.val - i.val - 1, ?_⟩, ?_⟩
  · unfold len; split <;> omega
  · ext
    simp only [edge_val]
    split <;> omega

lemma exists_vertex {i : Fin (w.length+1)} (hl : b.lo ≤ i) (hr : i ≤ b.hi) :
    ∃ j, b.vertex j = i := by
  refine ⟨⟨if b.forward then i.val - b.lo.val else b.hi.val - i.val, ?_⟩, ?_⟩
  · unfold len; split <;> omega
  · ext
    simp only [vertex_val]
    split <;> omega

@[simp] lemma step_rank (i : b.Edge) :
    (b.step i).rank = (w.get (b.edge i)).rank := by
  unfold step; split <;> rfl

@[simp] lemma step_factor (i : b.Edge) :
    (b.step i).factor = (w.get (b.edge i)).factor := by
  unfold step; split <;> rfl

@[simp] lemma offset_zero : b.offset 0 = 0 := Fin.partialSum_zero _

lemma offset_succ (i : b.Edge) :
    b.offset i.succ = b.offset i.castSucc + b.correction i := Fin.partialSum_succ ..

lemma wt_other {i : b.Edge} (ne : (b.step i).factor ≠ b.factor) :
    b.wt i = 0 := ite_eq_right ne

lemma wt_down {i : b.Edge} (he : (b.step i).factor = b.factor)
    (hd : (b.step i).down = true) :
    b.wt i = (b.step i).rank := by rw [wt, ite_eq_left he, ite_eq_left hd]

lemma wt_up {i : b.Edge} (he : (b.step i).factor = b.factor)
    (hd : (b.step i).down = false) :
    b.wt i = n - (b.step i).rank := by rw [wt, ite_eq_left he, ite_eq_right (by simp [hd])]

lemma correction_other {i : b.Edge} (ne : (b.step i).factor ≠ b.factor) :
    b.correction i = 0 := ite_eq_right (ne ∘ And.left)

lemma correction_down {i : b.Edge} (hd : (b.step i).down = true) :
    b.correction i = 0 := ite_eq_right (by simp [hd])

lemma correction_up {i : b.Edge} (he : (b.step i).factor = b.factor)
    (hd : (b.step i).down = false) :
    b.correction i = 1 := ite_eq_left ⟨he, hd⟩

end Polygon

namespace Mosaic

@[simp] lemma charge_zero (e : E) : charge w e 0 = 0 := Fin.partialSum_zero _

lemma charge_succ [DecidableEq E] (e : E) (i : Fin w.length) :
    charge w e i.succ =
      charge w e i.castSucc + if (w.get i).factor = e then (w.get i).charge else 0 := by
  rw [charge, Fin.partialSum_succ]
  congr 1
  congr 1

lemma charge_last [DecidableEq E] (e : E) :
    charge w e (Fin.last _) =
      ∑ i, if (w.get i).factor = e then (w.get i).charge else 0 := by
  rw [charge, FlagShape.sum_last]
  apply Finset.sum_congr rfl
  intro i _
  congr 1

lemma charge_list [DecidableEq E] (e : E) :
    charge w e (Fin.last _) =
      (w.map (fun s => if s.factor = e then s.charge else 0)).sum := by
  rw [charge_last, ← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get w, List.map_ofFn]
  rfl

lemma exponent_zero (e : E) : exponent w e 0 = 0 := by simp [exponent]

lemma exponent_last (a : Mosaic w) (e : E) : exponent w e (Fin.last _) = 0 := by
  simp [exponent, a.balance]

lemma exponent_idle {i : Fin w.length} {e : E} (ne : (w.get i).factor ≠ e) :
    exponent w e i.succ = exponent w e i.castSucc := by
  classical
  unfold exponent
  rw [charge_succ, ite_eq_right ne, add_zero]

lemma charge_edge [DecidableEq E] (b : Polygon w) (i : b.Edge) :
    charge w b.factor (b.vertex i.succ) =
      charge w b.factor (b.vertex i.castSucc) +
        if (b.step i).factor = b.factor then (b.step i).charge else 0 := by
  rw [b.vertex_succ, b.vertex_castSucc, Polygon.step]
  split
  · exact charge_succ ..
  · rw [charge_succ, Step.rev_factor, Step.rev_charge]
    split <;> omega

lemma charge_vertex (b : Polygon w) (i : b.Vertex) :
    charge w b.factor (b.vertex i) =
      charge w b.factor (b.vertex 0) - Fin.partialSum b.wt i + b.offset i * n := by
  classical
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [charge_edge, ih, Fin.partialSum_succ, Polygon.offset_succ, add_mul]
    split
    · rename_i h
      rw [Step.charge]
      split
      · rename_i d
        rw [b.correction_down d, b.wt_down h d, zero_mul]; omega
      · rename_i d
        rw [Bool.not_eq_true] at d
        rw [b.correction_up h d, b.wt_up h d, one_mul]
        have := (b.step j).rank_le
        omega
    · rename_i h
      rw [b.wt_other h, b.correction_other h, zero_mul]; omega

lemma exponent_vertex_last (a : Mosaic w) {b} (hb : b ∈ a.blocks) :
    exponent w b.factor (b.vertex (Fin.last b.len)) =
      exponent w b.factor (b.vertex 0) + (1 - b.offset (Fin.last b.len)) := by
  have hn := a.two_le
  have hn' : (n : ℤ) ≠ 0 := by omega
  unfold exponent
  rw [charge_vertex, FlagShape.sum_last, a.total b hb, ← Int.add_mul_ediv_right _ _ hn']
  rw [sub_mul, one_mul]
  congr 1
  omega

lemma unique (a : Mosaic w) {b c} (hb : b ∈ a.blocks) (hc : c ∈ a.blocks)
    (e : b.factor = c.factor) {i} (h : b.Holds i) (k : c.Holds i) : b = c := by
  rw [Polygon.holds_val] at h k
  rcases a.separate b hb c hc e with r | r | r
  · exact r
  all_goals omega

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
