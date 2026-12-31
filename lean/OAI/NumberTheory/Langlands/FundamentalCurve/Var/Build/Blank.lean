module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Receipt


/-!
# Blank slats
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
variable {D : Deck t} {ι : Type}

lemma clear_sup (hx : x.Neutral) (s : Finset ι) (f : ι → x.space.Cut)
    (h : ∀ i ∈ s, x.space.Clear (f i)) : x.space.Clear (s.sup f) := by
  classical
  have eq (X : x.space.Cut) : x.space.Clear X ↔ ∃ S : Sb hx.space.inN, R.nGen.sub S = X :=
    (R.exists_sub_nGen_iff hx.space.inN X).symm
  simp only [eq] at *
  induction s using Finset.induction with
  | empty => exact ⟨⊥, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨b,hb⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    exact ⟨a ⊔ b, by rw [R.exact_nGen.sub_sup, ha, hb, Finset.sup_insert]⟩

structure Deck.Clear (D : Deck t) : Prop where
  neutral {w} : 0 < w → (D.cell w).Neutral
  clear {w} : 0 < w → ∀ b, (D.cell w).space.Clear (D.ker w b)

lemma clear_bill [Ready t] [Fintype ι] (h : D.Clear) (s : ι → Slat D x) (hx : x.Neutral)
    (b : ι → Tickets) : x.space.Clear (bill s b) :=
  clear_sup hx _ _ fun _ _ ↦ clear_sup hx _ _ fun _ _ ↦
    (Ready.valid (t := t)).clear_insert _ hx (h.clear (Tile.pos _) _)

/-- Raw slot with n+1 copies. -/
structure Blank (D : Deck t) (w : ℝ) (n : ℕ) where
  src : Ctx R.Bundle
  neutral : src.Neutral
  tiles : ℕ → Tile D src
  width i : (tiles i).w = w
  sep {i j} : i ≤ n → j ≤ n → i ≠ j → (tiles i).e.Disjoint (tiles j).e
  cost : mass src = w ^ (n+1)

namespace Blank
variable {w : ℝ} {n : ℕ}

def single (h : D.Clear) (hw : 0 < w) : Blank D w 0 where
  src := D.cell w
  neutral := h.neutral hw
  tiles _ := .root D hw
  width _ := rfl
  sep := by intros; omega
  cost := by rw [D.space hw]; simp

def succ (h : D.Clear) (hw : 0 < w) (p : Blank D w n) : Blank D w (n+1) where
  src := p.src.pair (D.cell w)
  neutral := p.neutral.pair (h.neutral hw)
  tiles
    | 0 => (.root D hw : Tile D _).map (inr ..)
    | i+1 => (p.tiles i).map (inl ..)
  width := by rintro (_|i); exact rfl; exact p.width i
  sep := by
    rintro (_|i) (_|j) hi hj ne a b he
    · exact ne rfl
    · cases he
    · cases he
    · exact p.sep (by omega) (by omega) (by omega) a b (Sum.inl.inj he)
  cost := by rw [mass_pair, D.space hw, p.cost, pow_succ _ (n+1)]

def create (h : D.Clear) (hw : 0 < w) (n : ℕ) : Blank D w n :=
  Nat.rec (single h hw) (fun _ ↦ succ h hw) n

def slat (p : Blank D w n) : Slat D p.src := ⟨n+1, p.tiles⟩

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Compatible R] in
lemma fits (p : Blank D w n) (b : Band) :
    Fits (fun _ : Unit ↦ p.slat) (fun _ ↦ ⟨n+1,w,1,b⟩) where
  count _ := rfl
  width _ _ := p.width _
  sep hi hj ne := p.sep (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) fun eq ↦ ne (Prod.ext rfl eq)
  space := by simp [p.cost, Layout.cost]

end Blank
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
