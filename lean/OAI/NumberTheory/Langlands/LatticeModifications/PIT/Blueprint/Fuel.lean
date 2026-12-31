module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pump
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint.Tailor

/-!
# Refill flight inventory

Make the chips from one blueprint: use the first few chip indices of its allotted supply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint

open Cuisine Supply Filter

variable {k : ℕ}

/-- Pump chips. -/
def hose (p : Blueprint) (F : Face) (l : Lane) (j k : ℕ) (a : Pin p.n k) :=
  p.chipAt F l j k (finProdFinEquiv a)

lemma Supplies.hose_ok {p : Blueprint} {F : Face} {l : Lane} {j : ℕ} {K : Kit}
    (h : p.Supplies F l j K k) (hk : 1 ≤ k) :
    Plan K F p.x p.mark (p.reserve F l j) (p.hose F l j k) ∧
      ∀ a, p.hose F l j k a ⊆ l.cell p.batch j := by
  have hi : p.n * k.factorial ≤ p.size k :=
    Nat.mul_le_mul p.n.le_succ (Nat.le_mul_of_pos_left _ hk)
  let idx := fun a : Pin p.n k => (p.index k).symm ((finProdFinEquiv a).castLE hi)
  have e (a) : p.hose F l j k a = p.chip F l j k (idx a) := by simp [hose, chip, idx]
  refine ⟨⟨?_, ?_⟩, fun a => (e a).symm ▸ h.chip_in (idx a)⟩
  · intro a; rw [e]; exact h.chip_ok _
  · intro a b ne
    rw [e, e]
    apply h.disj
    exact fun eq => ne (finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val (p.size k))
      ((p.index k).symm.injective eq))))

variable {I : Type} {s : Station I} {l : I → Lane} {d : Roles I} {j : I → ℕ}

lemma Reaches.plan {U : UFrame I} {K : I → Kit} {F : Face}
    (h : Reaches U K F l d j) {p : Blueprint}
    (supp : F.supports p.x) (nn : 0 ≤ p.x) {k : I → ℕ}
    (hk : ∀ᶠ i in U.f, 1 ≤ k i ∧ k i ≤ p.cap (l i).n) :
    ∀ᶠ i in U.f,
      Plan (K i) F p.x p.mark (p.reserve F (l i) (j i)) (p.hose F (l i) (j i) (k i)) := by
  filter_upwards [hk, h.supplies supp nn] with i hk h
  exact ((h _ hk.2).hose_ok hk.1).1

lemma Reaches.lanelet (h : Reaches s.U s.K s.F l d j) (p : Blueprint) :
    Lanelet s d (fun i => p.reserve s.F (l i) (j i)) :=
  ⟨h.reserve_usage _, j, .of_forall fun _ _ => role_reserve⟩

lemma fresh_reaches {U : UFrame I} {K : I → Kit} {F : Face} {A : I → Tokens}
    (g : Supply.Growing U l) (h : ∀ᶠ i in U.f, (K i).Has F (l i))
    (m : ManyRoles U d) (a : RoleSpare U A) :
    ∃ j, Reaches U K F l d j ∧
      ∀ᶠ i in U.f, ∀ p : Blueprint, Disjoint (A i) (p.reserve F (l i) (j i)) := by
  -- Only address dimension equal to lane size can interfere here.
  let C i := (A i).filter fun t => t.addr.n = (l i).n
  have u : RoleSpare U C := a.mono (.of_forall fun _ => Finset.filter_subset _ _)
  obtain ⟨j, q, v, later⟩ := m.after g u (.of_forall fun _ _ t =>
    le_of_eq (Finset.mem_filter.mp t).2)
  refine ⟨_, ⟨g, h, q, v⟩, ?_⟩
  filter_upwards [later] with i later p
  apply Finset.disjoint_left.mpr
  intro t ht r
  apply (later t ?_).ne (role_reserve r)
  refine Finset.mem_filter.mpr ⟨ht, ?_⟩
  rcases Finset.mem_union.mp r with r|r <;> rw [Lane.cell_addr (pouch_in r)] <;> rfl


lemma Reaches.cell {U : UFrame I} {K : I → Kit} {F : Face}
    (h : Reaches U K F l d j) {p : Blueprint}
    (supp : F.supports p.x) (nn : 0 ≤ p.x) {k : I → ℕ}
    (hk : ∀ᶠ i in U.f, 1 ≤ k i ∧ k i ≤ p.cap (l i).n) :
    ∀ᶠ i in U.f, ∀ a, p.hose F (l i) (j i) (k i) a ⊆ (l i).cell p.batch (j i) := by
  filter_upwards [hk, h.supplies supp nn] with i hk h
  exact ((h _ hk.2).hose_ok hk.1).2

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint
