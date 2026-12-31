module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicBasic

/-! # Mosaic boundary gluing -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)

/-- Vertex i is not internal to any polygon in factor e. -/
def Boundary (e : E) (i : Fin (w.length+1)) : Prop :=
  ∀ b ∈ a.blocks, b.factor = e → i ≤ b.lo ∨ b.hi ≤ i

lemma boundary_zero (e : E) : a.Boundary e 0 := fun _ _ _ => Or.inl (Fin.zero_le _)

lemma boundary_last (e : E) : a.Boundary e (Fin.last _) := fun _ _ _ => Or.inr (Fin.le_last _)

lemma boundary_lo {b} (hb : b ∈ a.blocks) : a.Boundary b.factor b.lo := by
  intro c hc e
  have := b.lt
  rcases a.separate c hc b hb e with rfl | h | h <;> omega

lemma boundary_hi {b} (hb : b ∈ a.blocks) : a.Boundary b.factor b.hi := by
  intro c hc e
  have := b.lt
  rcases a.separate c hc b hb e with rfl | h | h <;> omega

lemma boundary_start {b} (hb : b ∈ a.blocks) : a.Boundary b.factor (b.vertex 0) := by
  rw [b.vertex_zero]
  split
  · exact a.boundary_lo hb
  · exact a.boundary_hi hb

lemma boundary_end {b} (hb : b ∈ a.blocks) :
    a.Boundary b.factor (b.vertex (Fin.last _)) := by
  rw [b.vertex_last]
  split
  · exact a.boundary_hi hb
  · exact a.boundary_lo hb

lemma boundary_vertex {b} (hb : b ∈ a.blocks) (v : b.Vertex)
    (h : a.Boundary b.factor (b.vertex v)) : v = 0 ∨ v = Fin.last _ := by
  rw [← b.vertex_injective.eq_iff, ← b.vertex_injective.eq_iff]
  have h' := h b hb rfl
  have bounds := b.vertex_bounds v
  rw [b.vertex_zero, b.vertex_last]
  split <;> omega

private lemma exists_block {e v} (h : ¬ a.Boundary e v) :
    ∃ b ∈ a.blocks, b.factor = e ∧ b.lo < v ∧ v < b.hi := by
  unfold Boundary at h
  push Not at h
  exact h

lemma edge_cases (e : E) (i : Fin w.length) :
    ((w.get i).factor ≠ e ∧ a.Boundary e i.castSucc ∧ a.Boundary e i.succ) ∨
      ∃ b ∈ a.blocks, b.factor = e ∧ b.Holds i := by
  refine or_iff_not_imp_right.mpr fun ne => ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact ne (a.cover i)
  · by_contra h
    obtain ⟨b, hb, rfl, hl, hr⟩ := a.exists_block h
    exact ne ⟨b, hb, rfl, hl.le, hr⟩
  · by_contra h
    obtain ⟨b, hb, rfl, hl, hr⟩ := a.exists_block h
    exact ne ⟨b, hb, rfl, Nat.le_of_lt_succ hl, hr.le⟩

lemma vertex_cases {P : E → Fin (w.length+1) → Prop}
    (boundary : ∀ e i, a.Boundary e i → P e i)
    (block : ∀ b ∈ a.blocks, ∀ v, P b.factor (b.vertex v))
    (e : E) (i : Fin (w.length+1)) : P e i := by
  by_cases h : a.Boundary e i
  · exact boundary e i h
  obtain ⟨b, hb, rfl, hl, hr⟩ := a.exists_block h
  obtain ⟨v, rfl⟩ := b.exists_vertex hl.le hr.le
  exact block b hb v

/-- Induction on boundaries, by crossing one polygon or one idle edge. -/
lemma boundary_induction {P : E → Fin (w.length+1) → Prop}
    (base : ∀ e, P e 0)
    (idle : ∀ e i, (w.get i).factor ≠ e → P e i.castSucc → P e i.succ)
    (block : ∀ b ∈ a.blocks,
      P b.factor (b.vertex 0) ↔ P b.factor (b.vertex (Fin.last _)))
    (e : E) (v : Fin (w.length+1)) (h : a.Boundary e v) : P e v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    cases v using Fin.cases with
    | zero => exact base e
    | succ i =>
      rcases a.edge_cases e i with ⟨ne, hl, _⟩ | ⟨b, hb, rfl, h₁, h₂⟩
      · exact idle _ _ ne (ih _ Fin.castSucc_lt_succ hl)
      have hh := (h b hb rfl).resolve_left
        (not_le_of_gt (h₁.trans_lt Fin.castSucc_lt_succ))
      have h' : i.succ = b.hi := le_antisymm h₂ hh
      rw [h'] at ih ⊢
      replace ih := ih _ b.lt (a.boundary_lo hb)
      have := block b hb
      rw [b.vertex_zero, b.vertex_last] at this
      split at this
      · exact this.mp ih
      · exact this.mpr ih


lemma exists_paste {A : Type*} (f : E → Fin (w.length+1) → A)
    (g : ∀ b, b ∈ a.blocks → b.Vertex → A)
    (h₀ : ∀ b (hb : b ∈ a.blocks), g b hb 0 = f b.factor (b.vertex 0))
    (h₁ : ∀ b (hb : b ∈ a.blocks), g b hb (Fin.last _) = f b.factor (b.vertex (Fin.last _))) :
    ∃ p : E → Fin (w.length+1) → A, (∀ e i, a.Boundary e i → p e i = f e i) ∧
      ∀ b (hb : b ∈ a.blocks) v, p b.factor (b.vertex v) = g b hb v := by
  have h (e i) : ∃ x, (a.Boundary e i → x = f e i) ∧
      ∀ b (hb : b ∈ a.blocks) v, b.factor = e → b.vertex v = i → x = g b hb v := by
    by_cases h : a.Boundary e i
    · refine ⟨_, fun _ => rfl, ?_⟩
      rintro b hb v rfl rfl
      rcases a.boundary_vertex hb v h with rfl | rfl
      · exact (h₀ b hb).symm
      · exact (h₁ b hb).symm
    obtain ⟨b, hb, rfl, hl, hr⟩ := a.exists_block h
    obtain ⟨v, rfl⟩ := b.exists_vertex hl.le hr.le
    refine ⟨g b hb v, fun hn => (h hn).elim, ?_⟩
    intro c hc u e k
    have bounds := c.vertex_bounds u
    rcases a.separate c hc b hb e with rfl | s | s
    · rw [c.vertex_injective k]
    all_goals omega
  exact ⟨fun e i => (h e i).choose, fun e i => (h e i).choose_spec.1,
    fun b hb v => (h ..).choose_spec.2 b hb v rfl rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
