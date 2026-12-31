module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Label.Pace

/-!
Repeat prices over the *whole* column and row of a dust problem.
Vanishing over a race is strong: one need not save any factor to
cover the number of terms here. This is because the set of cells is
finite on the race, even though both the number and sizes of cells
can grow without bound across the era.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Cell

open Supply Filter
open scoped Topology

variable (c : Cell Badge)

def bill (p : Badges → ℝ) : ℝ :=
  (∑ᶠ _i : Bits c.G, p c.A) + ∑ᶠ i : Pair c.G, p (c.A ∪ i.j)

lemma bill_nonneg {p : Badges → ℝ} (h : ∀ a, 0 ≤ p a) : 0 ≤ c.bill p :=
  add_nonneg (finsum_nonneg (fun _ => h _)) (finsum_nonneg (fun _ => h _))

lemma bill_div {p q : Badges → ℝ} {t : ℝ} (h : ∀ a, Label c a → p a / t = q a) :
    c.bill p / t = c.bill q := by
  classical
  let := Fintype.ofFinite (Pair c.G)
  simp only [bill,finsum_eq_sum_of_fintype,div_eq_mul_inv,add_mul,Finset.sum_mul] at h ⊢
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => h _ (.base _))
    (Finset.sum_congr rfl fun i _ => h _ (.row _ _ i.mates.mem))

variable {I : Type*} {F : Filter I} {p : I → Badges → ℝ}

lemma bill_tendsto
    (h : ∀ a, Label c a → Tendsto (fun i => p i a) F (𝓝 0)) :
    Tendsto (fun i => c.bill (p i)) F (𝓝 0) := by
  classical
  let := Fintype.ofFinite (Pair c.G)
  have h₁ : Tendsto (fun i => ∑ _k : Bits c.G, p i c.A) F (𝓝 (∑ _k : Bits c.G, (0:ℝ))) :=
    tendsto_finsetSum _ fun _ _ => h _ (.base _)
  have h₂ : Tendsto (fun i => ∑ k : Pair c.G, p i (c.A ∪ k.j)) F
      (𝓝 (∑ _k : Pair c.G, (0:ℝ))) :=
    tendsto_finsetSum _ fun k _ => h _ (.row _ _ k.mates.mem)
  simpa only [bill,finsum_eq_sum_of_fintype,Finset.sum_const_zero,add_zero] using h₁.add h₂

private lemma finite_on (b : Badges) :
    Set.Finite {c : Cell Badge | c.Fits b} := by
  classical
  refine (((Finset.finite_toSet b.powerset).prod (Finset.finite_toSet b.powerset.powerset)).image
    (fun p => Cell.mk p.1 p.2)).subset fun c (h : c.Fits b) => ?_
  exact ⟨⟨c.A,c.G⟩, ⟨Finset.mem_powerset.mpr h.sub,Finset.mem_powerset.mpr h.grains⟩, rfl⟩

lemma series_tendsto {C : I → Cell Badge} (b : Badges)
    (h : ∀ a : Badges, a ⊆ b → a.Nonempty → Tendsto (fun i => p i a) F (𝓝 0))
    (ok : ∀ᶠ i in F, (C i).Fits b ∧ (C i).A.Nonempty) :
    Tendsto (fun i => (C i).bill (p i)) F (𝓝 0) := by
  apply tendsto_def.2
  intro s hs
  classical
  have fin : Set.Finite {c : Cell Badge | c.Fits b ∧ c.A.Nonempty} :=
    (finite_on b).subset fun _ h => h.1
  have all : ∀ᶠ i in F, ∀ c ∈ fin.toFinset, c.bill (p i) ∈ s := by
    refine (eventually_all_finset _).mpr fun c cm => ?_
    have ⟨f,n⟩ := fin.mem_toFinset.mp cm
    exact (bill_tendsto c fun _ L => h _ (L.sub f) (n.mono L.lower)).eventually hs
  change ∀ᶠ i in F, _
  filter_upwards [all,ok] with i a k
  exact a _ (fin.mem_toFinset.mpr k)

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Cell
