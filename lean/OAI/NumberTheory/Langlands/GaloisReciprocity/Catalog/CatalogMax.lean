module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Catalog
import OAI.NumberTheory.Langlands.GaloisReciprocity.Roster.CheckFold
import Mathlib.Order.Zorn

/-!
# Maximizing the catalog
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Catalog
open Filter Roster

variable {t : Terrain} {c d : Catalog t}

/-- Ledger inclusion entails transfer of any finite list of tests. -/
theorem transfer_finite (hc : c.Laws) (hd : d.Laws) (h : c.ledger ≤ d.ledger)
    {σ : Roster} {s : Set (σ.Check t)} (hs : s.Finite) (hc' : c.has s) :
    d.has s := by
  obtain ⟨r,f,g,hgf⟩ := fold_checks s hs
  have hw : d.has (g.check ⁻¹' s) := h r (hc.pull g hc')
  refine hd.mono ?_ (hd.pull f hw)
  intro x hx
  change g.check (f.check x) ∈ s
  rwa [hgf x hx]

variable {I : Type} {l : Filter I} {cs : I → Catalog t}

/-- Ledger domination survives. -/
theorem Upper.keeps (hd : d.Laws) (h : Upper l cs d)
    (hc : c.Laws) (he : ∀ᶠ i in l, c.ledger ≤ (cs i).ledger) :
    c.ledger ≤ d.ledger := by
  intro r s hs
  obtain ⟨v,hsv,hv,hc'⟩ := hc.funds hs
  refine hd.mono hsv (h (fun _ => v) ?_ hv (fun _ hx => Eventually.of_forall fun _ => hx))
  filter_upwards [he] with i hi
  exact hi r hc'

theorem cofinal_frame (α : Type) [Preorder α] [Nonempty α] [IsDirectedOrder α] :
    ∃ U : UFrame (ℕ × α), U.CI ∧ Tendsto Prod.snd U.f atTop := by
  let l : Filter (ℕ × α) := atTop ×ˢ atTop
  let U : UFrame (ℕ × α) := ⟨Ultrafilter.of l⟩
  have le : U.f ≤ l := Ultrafilter.of_le l
  exact ⟨U, ⟨⟨Prod.fst, tendsto_fst.mono_left le⟩⟩, tendsto_snd.mono_left le⟩

variable {X : Type*} {w : X → Catalog t}

theorem Complete.exists_peak (h : Complete w) (x : X) :
    ∃ y, (w x).ledger ≤ (w y).ledger ∧ Peak w y := by
  let f := fun x => (w x).ledger
  have zz : ∃ m, f x ≤ m ∧ Maximal (fun x => x ∈ Set.range f) m := by
    refine zorn_le_nonempty₀ (Set.range f) ?_ _ ⟨x, rfl⟩
    intro s hs chain z hz
    have : Nonempty ↥s := ⟨⟨z,hz⟩⟩
    have : IsDirectedOrder ↥s := ⟨chain.directedOn.directed_val⟩
    obtain ⟨U,hU,hπ⟩ := cofinal_frame ↥s
    choose g hg using fun i : s => hs i.property
    obtain ⟨y,hy⟩ := h.upper U (fun i => g i.2)
    refine ⟨f y, ⟨y,rfl⟩, ?_⟩
    intro a ha
    obtain ⟨u,rfl⟩ := hs ha
    apply Upper.keeps (h.laws y) hy (h.laws u)
    filter_upwards [hπ.eventually (eventually_ge_atTop ⟨_,ha⟩)]
    intro i hi
    change f u ≤ f _
    rw [hg]
    exact hi
  obtain ⟨_,hxy,⟨y,rfl⟩,hy⟩ := zz
  exact ⟨y,hxy,fun z => hy ⟨z,rfl⟩⟩

variable {κ : Type} {σ : κ → Roster}

/-- Simultaneous compactness into *some* world. The hypothesis can often
be checked only on finite subsets in various worlds dominated by x,
using `transfer_finite`. -/
theorem Complete.joint (h : Complete w) (x : X)
    (s : ∀ k, Set ((σ k).Check t)) (financed : ∀ k, Funded (s k))
    (finite : ∀ k u, u ⊆ s k → u.Finite → (w x).has u) :
    ∃ y, (w x).ledger ≤ (w y).ledger ∧ ∀ k, (w y).has (s k) := by
  classical
  let α := (k : κ) → Finset ((σ k).Check t)
  obtain ⟨U,hU,hπ⟩ := cofinal_frame α
  obtain ⟨y,hy⟩ := h.upper U (fun _ => x)
  refine ⟨y, Upper.keeps (h.laws y) hy (h.laws x) (by simp), ?_⟩
  intro k
  apply hy (fun i => (i.2 k : Set _) ∩ s k)
    (Eventually.of_forall fun i =>
      finite k _ Set.inter_subset_right ((i.2 k).finite_toSet.inter_of_left _)) (financed k)
  intro a ha
  filter_upwards [hπ.eventually (eventually_ge_atTop (Function.update ⊥ k {a}))] with i hi
  exact ⟨hi k (by simp), ha⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Catalog
