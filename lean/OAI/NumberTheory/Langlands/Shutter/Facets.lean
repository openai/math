module

public import OAI.NumberTheory.Langlands.Shutter.Persist
import OAI.NumberTheory.Langlands.Finset.Direct

/-! Shutter partitions. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Shutter

attribute [local instance] Ranked.completeLattice
variable {C : Ac} [Abel C]
variable {X : C} [Ranked (Sb X)] [RankCC (Sb X)]
variable {ι : Type*}

/-- Partition into direct summands. -/
structure Facets (X : C) [Ranked (Sb X)] [RankCC (Sb X)] (ι : Type*) where
  tab : ι → Shutter X
  apart : ∀ ⦃i j⦄, i ≠ j → (tab i).lit ≤ (tab j).dim
  full : ⨆ i, (tab i).lit = ⊤

namespace Facets

open Langlands

variable (p : Facets X ι)

abbrev part (i) := (p.tab i).lit

lemma cohere : Cohere p.tab := by
  intro i j
  by_cases h : i = j
  · subst i; exact compat_self _
  exact ⟨keeps_le_dim (p.apart (Ne.symm h)), keeps_lit_le (p.apart h)⟩

abbrev Holds (U : Sb X) := ∀ i, (p.tab i).Keeps U

variable {U V : Sb X}

lemma pieces (h : p.Holds U) : ⨆ i, p.part i ⊓ U = U := by
  simpa only [p.full,top_inf_eq, inf_comm U] using (inf_iSup_lit p.cohere h).symm

lemma holds_iSup {f : ι → Sb X} (h : ∀ i, f i ≤ p.part i) : p.Holds (⨆ i, f i) := by
  refine fun i => keeps_iSup fun j => ?_
  by_cases s : j = i
  · exact keeps_le_lit (s ▸ h _)
  exact keeps_le_dim ((h j).trans (p.apart s))

lemma holds_of (h : U ≤ ⨆ i, p.part i ⊓ U) : p.Holds U := by
  rw [le_antisymm h (iSup_le fun _ => inf_le_right)]
  exact p.holds_iSup fun _ => inf_le_left

lemma dim (i) : (p.tab i).dim = ⨆ j : {j // j ≠ i}, p.part j := by
  apply le_antisymm _ (iSup_le fun j => p.apart j.2)
  rw [← p.pieces (fun j => (p.cohere j i).2)]
  refine iSup_le fun j => ?_
  by_cases h : j = i
  · rw [h,part,lit_inf_dim]; exact bot_le
  exact le_iSup_of_le ⟨j,h⟩ inf_le_left

lemma compatible {a : Shutter X} (h : ∀ i, a.Keeps (p.part i)) (i) :
    a.Compat (p.tab i) := by
  refine ⟨h i,?_⟩
  rw [p.dim]
  exact keeps_iSup fun _ => h _

variable {D : Ac} [Abel D] {Y : D} [Ranked (Sb Y)] [RankCC (Sb Y)]
variable {g : RankMono (Sb X) (Sb Y)}

abbrev Persists (g : RankMono (Sb X) (Sb Y)) := ∀ i, (p.tab i).Persists g

lemma persists_of (h : ⨆ i, g (p.part i) = ⊤) : p.Persists g := by
  refine fun i => persists_of_sup (top_le_iff.mp (h.ge.trans (iSup_le fun j => ?_)))
  by_cases e : j = i
  · subst j; exact le_sup_left
  exact (g.monotone (p.apart e)).trans le_sup_right

variable {p}

def Persists.after (h : p.Persists g) : Facets Y ι where
  tab i := (h i).after
  apart _ _ e := g.monotone (p.apart e)
  full := by simpa [p.full] using (p.cohere.map_iSup h).symm

lemma Persists.holds (h : p.Persists g) (u : p.Holds U) : h.after.Holds (g U) :=
  fun i => (h i).keeps (u i)

variable (p) [Fintype ι]

lemma rk_iSup [CutOK (Sb X)] {u : ι → Sb X} (h : ∀ i, u i ≤ p.part i) :
    rk (⨆ i, u i) = ∑ i, rk (u i) := by
  have w : Finset.univ.SupIndep u := by
    intro s _ i _ j
    exact (p.tab i).split.disjoint.mono (h i)
      (Finset.sup_le fun k l => (h k).trans (p.apart (ne_of_mem_of_not_mem l j)))
  simpa [Finset.sup_eq_iSup] using w.rk_sup rk_bot

lemma rk_sum [CutOK (Sb X)] (h : p.Holds U) :
    ∑ i, rk (p.part i ⊓ U) = rk U := by
  rw [← p.rk_iSup (fun _ => inf_le_left),p.pieces h]

lemma holds_of_rank [CutOK (Sb X)] (h : rk U ≤ ∑ i, rk (p.part i ⊓ U)) : p.Holds U := by
  rw [← p.rk_iSup (fun _ => inf_le_left)] at h
  exact p.holds_of (eq_of_le_of_rk_ge (iSup_le fun _ => inf_le_right) h).ge

def ofRank [CutOK (Sb X)] (u : ι → Sb X) (h : ⨆ i, u i = ⊤)
    (k : ∑ i, rk (u i) ≤ rk (⊤ : Sb X)) : Facets X ι where
  tab i := ⟨u i, ⨆ j : {j // j ≠ i}, u j, by
    classical
    constructor
    · have w : Finset.univ.SupIndep u := Finset.supIndep_of_sum_le_rk_sup rk_bot
        (by simpa [Finset.sup_eq_iSup,h] using k)
      exact (w (Finset.erase_subset i _) (Finset.mem_univ i)
          (Finset.notMem_erase _ _)).mono_right
        (iSup_le fun j => Finset.le_sup (by simpa using j.2))
    · rw [codisjoint_iff]
      refine top_le_iff.mp (h.ge.trans (iSup_le fun j => ?_))
      by_cases e : j = i
      · rw [e]; exact le_sup_left
      exact (le_iSup (fun j : {j // j ≠ i} => u j) ⟨j,e⟩).trans le_sup_right⟩
  apart {i j} hij := le_iSup (fun k : {k // k ≠ j} => u k) ⟨i,hij⟩
  full := h

end OAI.NumberTheory.Langlands.Shutter.Facets
