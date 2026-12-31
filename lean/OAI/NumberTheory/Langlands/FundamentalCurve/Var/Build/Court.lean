module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Footprint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Guard


/-!
# Guarded wall
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {α β ι ν : Type}
variable [Fintype α] [Fintype β] [Fintype ι]
variable {I : Type} {d : I → Deck t}

open Finset

open Classical in
/-- Roots and the leaves of selected pins. -/
def court (a : α ⊕ β → Layout) (S : Set β) : Finset (fringe a) :=
  {x | x.1 ∈ zone Set.univ S}

section
variable {a : α ⊕ β → Layout} {S T : Set β}

lemma mem_court {j : fringe a} :
    j ∈ court a S ↔ j.1 ∈ zone Set.univ S := by
  classical
  simp [court]

lemma court_mono (h : S ⊆ T) : court a S ⊆ court a T := by
  rintro (⟨j|j,_⟩) <;> rw [mem_court, mem_court]
  · exact id
  · exact @h _

lemma court_univ : court a Set.univ = univ := by
  apply eq_univ_of_forall
  rintro (⟨j|j,_⟩) <;> rw [mem_court] <;> trivial

end

variable (p : β → α → I → LProfile G) (a : α ⊕ β → Layout)

/-- Stay profiles in both directions. -/
def stay : α ⊕ β → α ⊕ β → I → LProfile G
  | .inl k, .inr j => fun i ↦ (p j k i).rev
  | .inr j, .inl k => p j k
  | .inl _, .inl _ => fun _ ↦ 0
  | .inr _, .inr _ => fun _ ↦ 0

abbrev sticks (i : I) (j k : fringe a) := stay p j.1 k.1 i

omit [Fintype α] [Fintype β] in
lemma sticks_sym (i : I) (S : Finset (fringe a)) :
    SymEdges S (sticks p a i) where
  rev := by rintro ⟨_|_,_⟩ _ ⟨_|_,_⟩ _ <;> simp [sticks, stay]
  diag := by rintro ⟨_|_,_⟩ _ <;> rfl

lemma court_cost (i : I) (j : β) (b) (S : Set β) :
    cost (court a S) (sticks p a i) ⟨.inr j,b⟩ =
      ∑ k, ((a (.inl k)).count : ℝ) * (p j k i).moment := by
  classical
  have h (k : α) : Sum.inl k ∈ zone Set.univ S := trivial
  simp [cost, court, sum_filter, sticks, fringe, Fintype.sum_sigma, stay, h]

variable (i : I)

lemma fence_eq (S : Set β) {s : α ⊕ β → Slat (d i) x} (h : Fits s a) :
    (fence p S).run i s = t.sec (court a S) (seats (tiles s a)) (sticks p a i) := by
  apply eq_of_forall_le_iff
  intro X
  simp only [fence_run, Rule.le_run_cable, h.count, le_sec, mem_court]
  constructor
  · rintro l ⟨j|j,z⟩ hj ⟨k|k,w⟩ hk
    · exact le_top.trans (Ready.valid.edge_zero ..).ge
    · exact (l k hk j w w.isLt z z.isLt).trans (Ready.valid.edge_rev ..).le
    · exact l j hj k z z.isLt w w.isLt
    · exact le_top.trans (Ready.valid.edge_zero ..).ge
  · exact fun l j hj k w hw z hz ↦ l ⟨.inr j,w,hw⟩ hj ⟨.inl k,z,hz⟩ trivial

/-- Full bands. -/
abbrev full (j : fringe a) := (a j.1).full

/-- Each pin row exit guarded using its cost to anchors. -/
structure Shield (D : Deck t) : Prop where
  root (k) : (a (.inl k)).full = none
  cuts (j) : ∃ r ≤ ∑ k, ((a (.inl k)).count : ℝ) * (p j k i).moment,
    D.Cuts (a (.inr j)).w (a (.inr j)).full r

variable {p a i} {s : α ⊕ β → Slat (d i) x}

/-- Joint loss in selected pin rows, plus roots (which do not lose). -/
abbrev pile (s : α ⊕ β → Slat (d i) x) (a : α ⊕ β → Layout) (S : Set β) :=
  loss (tiles s a) (court a S) (full a)

lemma Shield.secure (g : Shield p a i (d i)) (S : Set β)
    (h : Fits s a) (hx : x.Neutral) :
    Disjoint (pile s a S) ((fence p S).run i s) := by
  rw [fence_eq p a i S h]
  symm
  apply guard Ready.valid hx h.separate (court_mono (Set.empty_subset S)) (sticks_sym ..)
  · rintro ⟨j|j,b⟩ hj
    · exact g.root j
    · exact (show False from mem_court.mp hj).elim
  · rintro ⟨j|j,b⟩ _ n
    · exact (n (mem_court.mpr trivial)).elim
    · rw [court_cost]
      simp only [tiles, full, h.width]
      exact g.cuts j

omit [Arith.Compatible R] [Ready t] in
lemma Shield.pile_on (g : Shield p a i (d i)) (h : Fits s a) {S : Set β} {E}
    (e : ∀ j ∈ S, (a (.inr j)).full ≠ none → Sum.inr j ∈ E) :
    h.wire.on_ E (pile s a S) := by
  refine h.wire.sups fun j hj ↦ ?_
  by_cases n : full a j = none
  · rw [n, Tile.kern_none]
    exact h.wire.bot
  apply h.separate.on_kern
  rcases j with ⟨j|j,b⟩
  · exact (n (g.root j)).elim
  exact e j (mem_court.mp hj) n

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
