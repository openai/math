module

public import OAI.NumberTheory.Langlands.CubeGap
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Catching up

A slot grid generated via inventories carries two profiles:

* a spot, generated from the previous level by Koszul exactness at
  full price;
* an actual spread at possibly lower fee.

Thus the actual spread, with a lag of d steps, contains the spot.
This applies however many levels we traverse, as long as d additional
spare tokens are included in the grid. Full-price generation is only
needed on (d+1)-tuples; payment at lower prices is **also** only
needed on (d+1)-tuples.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sweep

open Cube
open scoped Ac

variable {C : Ac} [Abel C] {d : ℕ}

lemma top_from_gap {X : Vtx (d+1) → C}
    {f : ∀ v t, Edge v t → Mor (X v) (X t)} {S : ∀ v, Sb (X v)}
    (h : demand X f S (fun _ => ⊥) (d+1) ≤ supply X f S (fun _ => ⊥) (d+1))
    {T : Sb (X ⊤)}
    (gen : ∀ s e, (f s ⊤ e).push (S s) ≤ T) :
    S ⊤ ≤ T := by
  have top : layerCut X (fun _ => ⊥) (d+1+1) = ⊤ := by
    refine top_unique ?_
    rw [layerCut, Sb.le_prodPi_iff]
    rintro ⟨v,hv⟩
    have := level_add_codim v
    omega
  have bot : layerCut X (fun _ => ⊥) (d+1) = ⊥ := Sb.prodPi_bot _
  rw [demand, top, Mor.pull_top, inf_top_eq, supply, bot, bot_sup_eq] at h
  let t : Layer _ (d+1) := ⟨(⊤ : Vtx (d+1)), by simp [level]⟩

  have a := (bipro.proj _ t).push_mono h
  rw [layerCut, Sb.push_proj_prodPi, ← Mor.seq_push] at a
  refine a.trans ?_
  rw [Mor.push_le_iff, layerCut, Sb.prodPi_le_iff]
  intro s
  rw [← Mor.seq_pull, ← Mor.push_le_iff]
  change (bipro.entry (Cube.diff X f d) t s).push (S s) ≤ T
  rw [entry_diff]
  by_cases e : Edge s.val t.val
  · rw [inc_edge e]
    rcases sq_eq_one_iff.mp (show Cube.sign s.val t.val ^ 2 = 1 from by rw [pow_two]; exact e.sign_sq) with pos|neg
    · rw [pos, one_smul]; exact gen _ _
    · rw [neg, neg_smul, one_smul]
      simpa using gen s.val e
  · rw [inc_zero e]
    simp

open Finset

variable {α : Type} [DecidableEq α] {n : ℕ}

/-- Used positions. -/
def bits (v : Vtx n) := univ.filter fun j => v j

/-- Subcube on new axes. -/
def window (B : Finset α) (e : Fin n ↪ α) (v : Vtx n) :=
  B ∪ (bits v).map e

def Fresh (B : Finset α) (e : Fin n ↪ α) :=
  ∀ i, e i ∉ B

lemma bits_card (v : Vtx n) : #(bits v) = level v := by simp [bits, level]

lemma Fresh.card {B : Finset α} {e : Fin n ↪ α} (h : Fresh B e) (v) :
    #(window B e v) = #B + level v := by
  rw [window, card_union_of_disjoint, card_map, bits_card]
  exact disjoint_right.mpr fun _ h' => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp h'
    exact h i

lemma Fresh.missing {B : Finset α} {e : Fin n ↪ α} (h : Fresh B e)
    {v} {i} (hi : v i = false) :
    e i ∉ window B e v := by
  rw [window, mem_union, mem_map]
  rintro (t | ⟨j, hj, eq⟩)
  · exact h _ t
  · simp [bits, e.injective eq, hi] at hj

lemma window_step (B : Finset α) (e : Fin n ↪ α) {v t : Vtx n} {i}
    (h : Step v t i) :
    window B e t = insert (e i) (window B e v) := by
  have g : bits t = insert i (bits v) := by
    ext j
    by_cases hj : j = i
    · simp [bits,hj,h.tgt]
    · simp [bits,hj,h.same _ hj]
  simp [window,g]

lemma window_bot (B : Finset α) (e : Fin n ↪ α) : window B e ⊥ = B := by
  simp [window,bits]

lemma exists_window (W : Finset α) (h : n ≤ #W) :
    ∃ (B : Finset α) (e : Fin n ↪ α), Fresh B e ∧ window B e ⊤ = W := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card W by simpa)
  let e : Fin n ↪ α := f.trans (Function.Embedding.subtype _)
  refine ⟨W \ univ.map e, e, fun j h =>
    (mem_sdiff.mp h).2 (mem_map.mpr ⟨j, mem_univ _, rfl⟩), ?_⟩
  rw [window, show bits (⊤ : Vtx n) = univ by simp [bits]]
  exact sdiff_union_of_subset (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact (f j).property)


lemma Fresh.cons {i : α} {B : Finset α} (hi : i ∉ B) {f : Fin d ↪ α}
    (h : Fresh (insert i B) f) :
    ∃ e : Fin (d+1) ↪ α, Fresh B e ∧ e 0 = i := by
  refine ⟨⟨Fin.cons i f, Fin.cons_injective_iff.mpr ⟨?_, f.injective⟩⟩, ?_, by simp⟩
  · rintro ⟨j, rfl⟩; exact h j (mem_insert_self ..)
  · change ∀ j, Fin.cons (α := fun _ => α) i f j ∉ B
    refine Fin.cases (by simpa) (fun j => ?_)
    rw [Fin.cons_succ]
    exact fun m => h j (mem_insert_of_mem m)

structure Array (C : Ac) [Abel C] (α : Type) where
  X : Finset α → C
  edge : α → ∀ B B', Mor (X B) (X B')
  spot : ∀ B, Sb (X B)
  spread : ℕ → ∀ B, Sb (X B)

namespace Array

variable (A : Array C α)

/-- Conditions, on the little windows only. -/
noncomputable def rows (B : Finset α) (e : Fin n ↪ α) (v t) (h : Edge v t) :=
  A.edge (e h.step.choose) (window B e v) (window B e t)

structure Rules (d : ℕ) : Prop where
  begins B : A.spread 0 B = ⊤

  earns (B) (e : Fin (d+1) ↪ α) (he : Fresh B e) :
    demand (fun v => A.X (window B e v)) (A.rows B e)
      (fun v => A.spot (window B e v)) (fun _ => ⊥) (d+1) ≤
    supply (fun v => A.X (window B e v)) (A.rows B e)
      (fun v => A.spot (window B e v)) (fun _ => ⊥) (d+1)
  follows (B) (e : Fin (d+1) ↪ α) (he : Fresh B e)
      (j) (hj : j ≤ #B) (v t) (h : Edge v t) :
    (A.rows B e v t h).push (A.spread (j + level v) (window B e v)) ≤
      A.spread (j + level t) (window B e t)

variable {A} {f : Fin d ↪ α}

lemma Rules.single (r : A.Rules d) {B : Finset α} {i} (hi : i ∉ B)
    (hf : Fresh (insert i B) f) (j) (hj : j ≤ #B) :
    (A.edge i B (insert i B)).push (A.spread j B) ≤
      A.spread (j+1) (insert i B) := by
  obtain ⟨e, he, ei⟩ := hf.cons hi
  let t : Vtx (d+1) := fun j => decide (j = 0)
  have k : Step ⊥ t 0 := ⟨rfl, by simp [t], by intro j h; simp [t,h]⟩
  have q : k.edge.step.choose = 0 := by simpa [t] using k.edge.step.choose_spec.tgt
  have a := r.follows B e he j hj ⊥ t k.edge
  rwa [rows, q, window_step _ _ k, window_bot, ei, k.edge.level,
    show level (⊥ : Vtx (d+1)) = 0 by simp [level], add_zero] at a

theorem Rules.catches (r : A.Rules d) (W) (bank : Fresh W f) :
    A.spot W ≤ A.spread (#W-d) W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases short : #W ≤ d
    · rw [Nat.sub_eq_zero_of_le short, r.begins]
      exact le_top
    obtain ⟨B, e, he, rfl⟩ := exists_window W (Nat.lt_of_not_le short)
    refine top_from_gap (r.earns B e he) (fun s h => ?_)
    have step := h.step.choose_spec
    unfold rows
    rw [window_step B e step] at *
    have miss := he.missing step.src
    have prev := ih _ (ssubset_insert miss) (fun j m => bank j (mem_insert_of_mem m))
    rw [card_insert_of_notMem miss] at *
    rw [show #(window B e s) + 1 - d = (#(window B e s) - d) + 1 by omega]
    exact (Mor.push_mono _ prev).trans (r.single miss bank _ (Nat.sub_le _ _))

end Array

variable {m : ℕ}

def point (A : Finset (Fin m)) : Vtx m := fun i => decide (i ∈ A)

lemma point_level (A : Finset (Fin m)) : level (point A) = #A := by
  have : bits (point A) = A := by ext; simp [bits, point]
  rw [← bits_card, this]

lemma Fresh.step {B} {e : Fin n ↪ Fin m} (h : Fresh B e)
    {v t i} (k : Step v t i) :
    Step (point (window B e v)) (point (window B e t)) (e i) := by
  rw [window_step B e k]
  have miss := h.missing k.src
  exact ⟨by simp [point,miss], by simp [point], by intro j ne; simp [point,ne]⟩

lemma Fresh.edge {B} {e : Fin n ↪ Fin m} (h : Fresh B e)
    {v t} (k : Edge v t) :
    Edge (point (window B e v)) (point (window B e t)) :=
  (h.step k.step.choose_spec).edge

lemma Fresh.dir {B} {e : Fin n ↪ Fin m} (h : Fresh B e)
    {v t} (k : Edge v t) :
    (h.edge k).step.choose = e k.step.choose :=
  by_contra fun ne => (h.edge k).step.choose_spec.ne
    ((h.step k.step.choose_spec).same _ ne)

lemma bank_exists (k d : ℕ) :
    ∃ (W : Finset (Fin (k+d))) (f : Fin d ↪ Fin (k+d)), #W = k ∧ Fresh W f := by
  obtain ⟨W,f,h,a⟩ := exists_window (α := Fin (k+d)) univ (n := d) (by simp)
  refine ⟨W,f,?_,h⟩
  have := h.card ⊤
  rw [a] at this
  simpa [level] using this.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Sweep
