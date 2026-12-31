module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Account
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Clauses

/-!
# Register clause operations

Pullbacks along the currency projection commute with right adjoints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register

open Filter Mirror Epic Crate Depths
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Gear}
    {S : Type*} {X : Wire g}
    {p : Register U g S X} {E F : Plate g X} {a b : S → ℝ} {J : Type*}

/-- Scalar preimage in register units. -/
def τpull (p : Register U g S X) (t : ℝ) (E : Plate g X) : Plate g X :=
  fun i => (tau ((p.crate.stall i).width * t) _).pull (E i)

theorem pre_τpull (p : Register U g S X) (t : ℝ) (E : Plate g X) :
    p.pre (p.τpull t E) = p.crate.pull t (p.pre E) := by
  funext i
  unfold τpull pre Account.pre Crate.pull
  rw [← Mor.seq_pull, ← tau_nat, Mor.seq_pull]
  rfl

theorem Pays.pull_erase (h : p.Pays a E) (hp : p.crate.Healthy) (ha : p.crate.Room a)
    {t : ℝ} (ht : 0 ≤ t) : p.Pays (eraseFee a t) (p.τpull t E) := by
  rw [Pays,pre_τpull]
  exact Crate.Pays.pull_erase h hp ha ht

theorem Full.pull_erase (h : p.Full a E) (hp : p.crate.Healthy) (ha : p.crate.Room a)
    {t : ℝ} (ht : 0 ≤ t) : p.Full (eraseFee a t) (p.τpull t E) := by
  rw [Full,pre_τpull]
  exact Crate.Full.pull_erase h hp ha ht

private theorem pre_t (p : Register U g S X) : p.pre ⊤ = ⊤ :=
  funext fun _ => Mor.pull_top ..

private theorem pre_m (p : Register U g S X) (E F : Plate g X) :
    p.pre (E ⊓ F) = p.pre E ⊓ p.pre F :=
  funext fun _ => Mor.pull_inf ..

theorem pre_clauses (p : Register U g S X) (s : Finset J) (u : J → Plate g X) :
    p.pre (s.inf u) = s.inf (fun j => p.pre (u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, pre_t]
  | @insert _ _ _ ih => rw [Finset.inf_insert,pre_m,ih,Finset.inf_insert]

theorem Pays.max_inf (ha : p.Pays a E) (hb : p.Pays b F) :
    p.Pays (a ⊔ b) (E ⊓ F) := by
  rw [Pays,pre_m]; exact Crate.Pays.max_inf ha hb

theorem Full.max_inf (ha : p.Full a E) (hb : p.Full b F) :
    p.Full (a ⊔ b) (E ⊓ F) := by
  rw [Full,pre_m]; exact Crate.Full.max_inf ha hb

theorem zero_top (p : Register U g S X) : p.Full 0 ⊤ := by
  rw [Full,pre_t]; exact Crate.zero_top _

theorem maxFee_full (s : Finset J) (f : J → S → ℝ) (u : J → Plate g X)
    (h : ∀ j ∈ s, p.Full (f j) (u j)) : p.Full (maxFee s f) (s.inf u) := by
  rw [Full,pre_clauses]
  exact Crate.maxFee_full _ _ _ h

theorem maxFee_pays (s : Finset J) (f : J → S → ℝ) (u : J → Plate g X)
    (h : ∀ j ∈ s, p.Pays (f j) (u j)) : p.Pays (maxFee s f) (s.inf u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty,maxFee_empty]
    exact Crate.Full.pays (p.zero_top)
  | @insert j s hj ih =>
    rw [maxFee_insert hj, Finset.inf_insert]
    rw [Finset.forall_mem_insert] at h
    exact h.1.max_inf (ih h.2)

theorem pays_cover [Fintype J] (u : J → Plate g X) (f : J → S → ℝ)
    (h : ∀ j, p.Pays (f j) (u j)) (le : ∀ x, ∃ j, a x ≤ f j x) :
    p.Pays a (Finset.univ.inf u) := by
  refine Crate.Pays.anti (maxFee_pays _ f u fun j _ => h j) (fun x => ?_)
  obtain ⟨j,l⟩ := le x
  exact (le_maxFee_apply ..).mpr (.inr ⟨j,Finset.mem_univ _,l⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register
