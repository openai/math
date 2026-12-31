module

public import OAI.NumberTheory.Langlands.Search.Scan
public import OAI.NumberTheory.Langlands.Search.Lift
public import OAI.NumberTheory.Langlands.UFrame.OrderedRing
public import OAI.Analysis.Langlands.Approx

/-!
# Output of the lower search estimate

Along the search ultrafilter:
* At each fixed offset threshold, the mass is asymptotically at least the
  predicted mass.
* In case of asymptotic equality, a pre-limit form of the two-test min-plus-call
  bound. We use right Riemann sums on each side of the strike, measured relative to
  pool rank. Tests can vary along the first ultrafilter (before choosing scales).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open scoped _root_.OAI.Analysis.Langlands
open Filter

/-- Right Riemann sum of restricted level masses, normalized to the pool. -/
def cutSum {S : Type} [CompleteLattice S] [Ranked S] (P : S) (F : Score S)
    (l u : ℝ) (k : ℕ) : ℝ :=
  (u - l) / k * ∑ j : Fin k,
    rk (P ⊓ F.ge (l + (u - l) * (j.val + 1 : ℝ) / k)) / rk P

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]

structure Lower (H : ∀ w : d.Ω, Score (L w.2) → Score (S w)) (P : ∀ w, ℝ → S w) : Prop where
  size (z : ℝ) :
    d.W.std (Real.exp (-z)) ≦ₙ d.W.cls (fun w => rk (P w z) / (d.cfg w).mass)
  test (z : ℝ)
      (heq : d.W.cls (fun w => rk (P w z) / (d.cfg w).mass) ≈ₙ d.W.std (Real.exp (-z)))
      (f g : ∀ i, Score (L i))
      (l a u : ℝ) (hla : l ≤ a) (hau : a ≤ u) (hlu : l < u)
      (hf : ∀ᶠ i in d.U.f, (f i).InRange l u)
      (hg : ∀ᶠ i in d.U.f, (g i).InRange l u) (k : ℕ) (hk : 0 < k) :
    d.W.std l +
      d.W.cls (fun w => cutSum (P w z) (H w (f w.2)) l a k) +
      d.W.cls (fun w => cutSum (P w z) (H w (g w.2)) a u k) ≦ₙ
        d.W.cls (fun w => (f w.2 ⊔ g w.2).mean / den (L w.2))

end OAI.NumberTheory.Langlands.Search
