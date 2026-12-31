module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScepterBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Comb

/-! # Prices survive simultaneous projection -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG Space Filter

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {ι : Type} [Finite ι] {κ : Type*} [Fintype κ]
  {X : Node k} {H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd} {t : Set X.space.Pt}
  {j : ℕ} {x y : κ → X.K} {c : κ → ℂ} {A : MvPolynomial ι ℂ}

variable (p) in
lemma Balance.sifted (h : X.Balance H j x c A) s :
    X.Balance H j (fun i => sift p j (X := X) s (x i)) c A :=
  fun m f read => h (m.comp (sift p j (X := X) s)) f
    (fun _ _ e => read (e.sifted p s))

variable (p) in
lemma BalanceOn.sifted (h : X.BalanceOn H j t x c A) s :
    X.BalanceOn H j t (fun i => sift p j (X := X) s (x i)) c A := by
  intro Y u red range
  simp_rw [Map.kPull_sift]
  exact (h u red range).sifted p s

lemma Balance.comb (h : X.Balance H j x c A) (r : ∀ i, Comb p j (x i) (y i)) :
    X.Balance H j y c A := by
  obtain ⟨s,e⟩ := (eventually_all.mpr r).exists
  rw [← funext e]
  exact h.sifted p s

lemma BalanceOn.comb (h : X.BalanceOn H j t x c A) (r : ∀ i, Comb p j (x i) (y i)) :
    X.BalanceOn H j t y c A :=
  fun _ u red range => (h u red range).comb fun i => (r i).pull u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
