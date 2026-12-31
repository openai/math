module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Short
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Peeling


/-!
# Kernel immunity over anchor sets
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

open Finset
variable {A S : Finset ι} {P : ι → ι → LProfile G}

lemma cost_mono (h : A ⊆ S) (i : ι) :
    cost A P i ≤ cost S P i :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ LProfile.moment_nonneg _)

/-- Joint kernel disjoint from section if individual exits guarded using
only the costs to a set of anchor vertices (which themselves don't exit). -/
lemma guard {p : ι → Tile D x} (v : t.Valid) (hx : x.Neutral) (sp : Separate p)
    (sub : A ⊆ S) (sym : SymEdges S P) (b : ι → Band)
    (hA : ∀ i ∈ A, b i = none)
    (g : ∀ i ∈ S, i ∉ A → ∃ r ≤ cost A P i, D.Cuts (p i).w (b i) r) :
    Disjoint (t.sec S (seats p) P) (loss p S b) := by
  classical
  have sub' {i} (hi : i ∈ S) : insert i A ⊆ S := insert_subset hi sub
  have bot {i} (hi : i ∈ A) : (p i).kern (b i) = ⊥ := by rw [hA i hi, Tile.kern_none]
  intro X hX l
  refine sp.wire.restoreMany (s := S) (F := fun i ↦ ↑(insert i A))
    (fun i _ ↦ sp.on_kern (mem_insert_self i A) (b i))
    (fun i _ ↦ sp.on_sec (insert i A) P) ?_ ?_
    (fun _ _ ↦ sp.wire.bot) (fun i hi ↦ hX.trans (sec_subset (sub' hi))) (l.trans le_sup_left)
  · intro i _ j _ n
    by_cases h : j ∈ A
    · rw [bot h]
      exact sp.wire.bot
    · apply sp.on_kern
      simpa [n.symm] using h
  · intro i hi
    by_cases h : i ∈ A
    · rw [bot h]
      exact disjoint_bot_left
    obtain ⟨_,l,c⟩ := g i hi h
    exact single_disjoint v sp hx (mem_insert_self ..) (sym.mono (sub' hi)) c
      (l.trans (cost_mono (subset_insert ..) _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
