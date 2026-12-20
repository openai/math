/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Shares

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Bank

open Pattern
open scoped Classical
variable {I X K : Type} [Field K] (φ : K →+* ℂ)
  (u : I → X → K)

/-- Dew grade. -/
def grade := (1 : Submodule ℂ (X → ℂ)) ⊔ ⨆ i, cell (φ ∘ u i)

section
variable [Fintype I]

private abbrev Cuts (I : Type) [Fintype I] (d : ℕ) :=
  { r : I → ℕ // ∑ i, r i ≤ d }

private def shares (d) (a : Cuts I d) := ∏ i, u i ^ (a.val i)

private theorem grade_shares (d : ℕ) :
    (grade φ u) ^ d ≤ sheets φ (shares u d) := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le,sheets]
    have h := mem_cards (fun a => φ ∘ shares u 0 a) ⟨fun _ => 0, by simp⟩
    convert h using 1
    funext; simp [shares]
  | succ d ih =>
    let f := fun a => φ ∘ shares u (d+1) a
    have mem (a : Cuts I d) : φ ∘ shares u d a ∈ cards f :=
      mem_cards f ⟨a.val, Nat.le_succ_of_le a.property⟩
    rw [pow_succ]
    apply (mul_le_mul' ih le_rfl).trans
    rw [grade, Submodule.mul_sup, mul_one, Submodule.mul_iSup]
    refine sup_le (cards_le.mpr mem) (iSup_le fun i => ?_)
    rw [sheets,cell_cards,cards_mul,cards_le]
    rintro ⟨a,_|_⟩
    · simpa [sheets,f] using mem a
    · let e (j : I) := a.val j + if i = j then 1 else 0
      have s : ∑ j, e j ≤ d + 1 := by
        simpa [e,Finset.sum_add_distrib] using a.property
      change _ ∈ cards f
      convert mem_cards f ⟨e,s⟩ using 1
      have ee : shares u (d+1) ⟨e,s⟩ = shares u d a * u i := by
        simp only [shares,e,pow_add,Finset.prod_mul_distrib]
        simp
      funext; simp [f,ee]

end

variable {A : Type} {D B d : ℕ}

abbrev Shelves (A I : Type) (D : ℕ) := A ⊕ (I × Fin D)

def stock (f : A → X → K) (B D : ℕ) : Shelves A I D → X → K :=
  Sum.elim f (fun p => u p.1 ^ bit B p.2.val)

def weight (B : ℕ) : Shelves A I D → ℕ :=
  Sum.elim (fun _ => 0) (fun p => bit B p.2.val)

def permit (B d : ℕ) (r : Shelves A I D → Prop) : Prop :=
  accent (weight B) (fun _ => True) r ≤ d

set_option backward.isDefEq.respectTransparency false in
/-- Unrestricted flat keys plus weighted dew. -/
theorem sheets_stock [Fintype I] [Fintype A] (f : A → X → K)
    (h : d ≤ limit B D) :
    (∏ i, cell (φ ∘ f i)) * grade φ u ^ d ≤
      sheets φ (stamp (stock u f B D) (permit B d)) := by
  rw [← sheets_word]
  apply (mul_le_mul' le_rfl (grade_shares ..)).trans
  rw [← sheets_overlays,sheets,cards_le]
  rintro ⟨s,a⟩
  have le i := (Finset.single_le_sum (f:=a.val) (fun _ _ => by omega)
    (Finset.mem_univ i)).trans (a.property.trans h)
  choose t e using fun i => (bit_runs B).split (le i)
  let r : Shelves A I D → Prop := Sum.elim s (fun p => t p.1 p.2)
  have adm : permit B d r := by
    simp only [permit, accent, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
      Fintype.sum_prod_type, weight, r, Sum.elim_inl, Sum.elim_inr, true_and]
    have hz : (∑ i, if s i then (0 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by split <;> rfl
    rw [hz, zero_add]
    exact (Finset.sum_congr rfl (fun i _ => e i)).le.trans a.property
  have eq : stamp (stock u f B D) (permit B d) r =
      word f s * shares u d a := by
    rw [stamp, ite_eq_left adm]
    simp only [word,finprod_eq_prod_of_fintype,Fintype.prod_sum_type,
      Fintype.prod_prod_type, stock,r, shares, Sum.elim_inl, Sum.elim_inr]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [← e i,← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j _ => by by_cases h : t i j <;> simp [h]
  change φ ∘ (word f s * shares u d a) ∈ _
  rw [← eq]
  exact mem_cards _ _

end OAI.NumberTheory.RankCircuits.Spectral.Bank
