module

public import OAI.NumberTheory.Langlands.Shape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model

/-! # Finite words of the pool, with explicit tensor shape -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pool

open scoped Classical

variable {V : Type*}

/-- A shaped word. -/
structure Word (P : Pool V) where
  ctx : Ctx V
  slot : ctx.pos → P.I
  injective : Function.Injective slot
  label : ∀ t, P.wire (slot t) = ctx.lab t

abbrev emptyWord (P : Pool V) : P.Word :=
  ⟨.one, Empty.elim, (by intro i; cases i), by intro i; cases i⟩

abbrev single (P : Pool V) (X : V) (i : P.I) (h : P.wire i = X) : P.Word :=
  ⟨.leaf X, fun _ => i, by rintro ⟨⟩ ⟨⟩ _; rfl, fun _ => h⟩

namespace Word

variable {P : Pool V}

def rows (w : P.Word) : Finset P.I :=
  Finset.univ.map ⟨w.slot,w.injective⟩

theorem mem_rows {w : P.Word} {i} : i ∈ w.rows ↔ ∃ t, w.slot t = i := by simp [rows]

@[simp] theorem slot_mem_rows (w : P.Word) (t) : w.slot t ∈ w.rows :=
  mem_rows.mpr ⟨t,rfl⟩

@[simp] theorem rows_emptyWord : P.emptyWord.rows = ∅ := by
  ext
  rw [mem_rows]
  exact iff_of_false (by rintro ⟨t,_⟩; cases t) (by simp)

@[simp] theorem rows_single (X i h) : (P.single X i h).rows = {i} := by
  ext
  rw [mem_rows, Finset.mem_singleton]
  exact ⟨by rintro ⟨t,rfl⟩; rfl, by rintro rfl; exact ⟨(),rfl⟩⟩

/-- Move a word. -/
abbrev move (w : P.Word) (p : P.Move) : P.Word :=
  ⟨w.ctx, fun t => p (w.slot t), p.injective.comp w.injective,
    fun t => (p.label _).trans (w.label t)⟩

@[simp] theorem rows_move (w : P.Word) (p : P.Move) :
    (w.move p).rows = w.rows.map p.emb := by
  rw [rows, rows, Finset.map_map]; rfl

/-- Concatenate two disjoint words. -/
abbrev pair (w v : P.Word) (h : Disjoint w.rows v.rows) : P.Word :=
  ⟨w.ctx.pair v.ctx, Sum.elim w.slot v.slot,
   by
    rintro (s|s) (t|t) e
    · exact congrArg Sum.inl (w.injective e)
    · change w.slot s = v.slot t at e
      exact (Finset.disjoint_left.mp h (w.slot_mem_rows s) (e.symm ▸ v.slot_mem_rows t)).elim
    · change v.slot s = w.slot t at e
      exact (Finset.disjoint_left.mp h (w.slot_mem_rows t) (e ▸ v.slot_mem_rows s)).elim
    · exact congrArg Sum.inr (v.injective e),
   by rintro (s|s); exact w.label s; exact v.label s⟩

@[simp] theorem rows_pair (w v : P.Word) (h) :
    (w.pair v h).rows = w.rows ∪ v.rows := by
  ext
  rw [Finset.mem_union, mem_rows, mem_rows, mem_rows]
  exact Sum.exists

end Word

theorem exists_word (P : Pool V) (s : Finset P.I) : ∃ w : P.Word, w.rows = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P.emptyWord, Word.rows_emptyWord⟩
  | @insert i s hi ih =>
    obtain ⟨w,rfl⟩ := ih
    refine ⟨(P.single _ i rfl).pair w (by simpa using hi), ?_⟩
    simp
