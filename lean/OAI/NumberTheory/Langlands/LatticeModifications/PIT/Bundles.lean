module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KTest
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Bundling moves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

variable {α : Type*} {s : Station I} {w : Qty}

def clump (Y : α → I → Tokens) (b : Finset α) (i : I) : Tokens :=
  b.biUnion (fun j => Y j i)

structure Walks (s : Station I) (w : Qty) (Y : α → I → Tokens) : Prop where
  each : ∀ j, Walk s w (Y j)
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))

variable {Y : α → I → Tokens}

lemma Walks.disjoint (h : Walks s w Y) {b : Finset α} {j} (hj : j ∉ b) :
    ∀ᶠ i in s.U.f, Disjoint (Y j i) (clump Y b i) := by
  filter_upwards [h.disj] with i hi
  rw [Finset.disjoint_left]
  intro t tj tm
  obtain ⟨k,hk,tk⟩ := Finset.mem_biUnion.mp tm
  exact Finset.disjoint_left.mp (hi (fun e : j = k => hj (e ▸ hk))) tj tk

lemma Walk.empty (e : s.trim (fun _ => ∅)) : Walk s 0 (fun _ => ∅) where
  width := by
    simp only [HasWidth,Tokens.width_empty]
    exact Approaches.const (s.F.supports_zero)
  allowed := ⟨by simp,by simp [Tokens.Fits]⟩
  trim := e
  plain := by simp [Tokens.Plain]

lemma Walks.clump (h : Walks s w Y) (join : JoinTrim s)
    (e : s.trim (fun _ => ∅)) (b : Finset α) :
    Walk s (b.card • w) (clump Y b) := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_smul,
      show PIT.clump Y ∅ = (fun _ => ∅) from funext fun _ => by simp [PIT.clump]]
    exact Walk.empty e
  | @insert j b hj ih =>
    rw [Finset.card_insert_of_notMem hj, succ_nsmul',
      show PIT.clump Y (insert j b) = (fun i => Y j i ∪ PIT.clump Y b i) from
        funext fun _ => by simp [PIT.clump]]
    exact (h.each j).union ih join (h.disjoint hj)

open Cube

variable {n : ℕ} {Y : Fin n → I → Tokens}

lemma Walks.full (h : Walks s w Y) (j : JoinTrim s) (e : s.trim (fun _ => ∅)) :
    Walk s (n • w) (full Y) := by simpa using! h.clump j e Finset.univ

lemma Walks.fill (h : Walks s w Y) (j : JoinTrim s) (e : s.trim (fun _ => ∅))
    (v : Vtx n) :
    Walk s (level v • w) (fill Y v) := by
  simpa [level,← Finset.sum_filter] using! h.clump j e (Finset.univ.filter (fun i => v i))

lemma Block.walks (h : Block s w Y) (hs : s.F.supports w) :
    Walks s w Y := ⟨fun j => (h.steps j).walk hs, h.disj⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
