module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh

/-!
# Ordered hiring from roles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Filter

/-- Hire a sequence of roles starting at index b. -/
def hire (S : Set ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => sInf {i | i ∈ S ∧ b ≤ i}
  | k+1 => sInf {i | i ∈ S ∧ hire S b k < i}

private theorem pick {S : Set ℕ} {n : ℕ}
    (h : ∀ b, ∃ i ∈ S, b ≤ i ∧ i ≤ b+n) (b) :
    let i := sInf {i | i ∈ S ∧ b ≤ i}
    i ∈ S ∧ b ≤ i ∧ i ≤ b+n := by
  obtain ⟨i,a,k,q⟩ := h b
  obtain ⟨t,u⟩ := Nat.sInf_mem (s := {i | i ∈ S ∧ b ≤ i}) ⟨i,a,k⟩
  exact ⟨t,u,(Nat.sInf_le (s := {i | i ∈ S ∧ b ≤ i}) ⟨a,k⟩).trans q⟩

private theorem hire_spec {S : Set ℕ} {n : ℕ}
    (h : ∀ b, ∃ i ∈ S, b ≤ i ∧ i ≤ b+n) (b k) :
    hire S b k ∈ S ∧ b ≤ hire S b k ∧ hire S b k ≤ b+(k+1)*(n+1) := by
  induction k with
  | zero =>
    obtain ⟨a,t,q⟩ := pick h b
    exact ⟨a,t,q.trans (by simp)⟩
  | succ k ih =>
    rw [hire]
    obtain ⟨a,t,q⟩ := pick h ((hire S b k)+1)
    exact ⟨a,ih.2.1.trans (le_of_lt t), q.trans (by rw [Nat.succ_mul]; omega)⟩


namespace ManyRoles

variable {I : Type} {U : UFrame I} {r : I → Set ℕ} {b : I → ℕ}

theorem hiring (h : ManyRoles U r) :
    ∀ᶠ i in U.f, ∀ b, Function.Injective (hire (r i) b) ∧
      ∀ k, hire (r i) b k ∈ r i ∧ b ≤ hire (r i) b k := by
  obtain ⟨n,u⟩ := h
  exact u.mono fun _ t b =>
    ⟨(strictMono_nat_of_lt_succ (fun _ => (pick t (_+1)).2.1)).injective,
     fun k => let ⟨a,g,_⟩ := hire_spec t b k; ⟨a,g⟩⟩

theorem hire_pocket (h : ManyRoles U r)
    {l} (g : Growing U l) (p : Pocket U l b) (k) :
    Pocket U l (fun i => hire (r i) (b i) k) := by
  obtain ⟨n,u⟩ := h
  exact (p.add_const g ((k+1)*(n+1))).mono (u.mono fun _ t => (hire_spec t _ _).2.2)

end ManyRoles

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
