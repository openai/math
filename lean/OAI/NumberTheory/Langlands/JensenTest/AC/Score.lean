module

public import OAI.NumberTheory.Langlands.JensenTest.AC
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.JensenTest.AC.Price
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# Jensen for analytically varying scored tensors

By the sector criterion on powers, harmonicity absorbs the changing
scores and we reduce to ordinary unscored price Jensen.
-/

public section

namespace OAI.NumberTheory.Langlands.JensenTest.AC

open Analysis.Langlands

open Tensor

variable
  {Ω K X : Type} [TopologicalSpace Ω] [NormedField K] [Nonempty X]
  {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}
  {p : Price X K} {τ : Tariff K}
  (h : J.AC R)
  (hp : p.Law τ) (side : τ.side = 0) (ab : ∀ x, τ.abs x = ‖x‖)

private lemma shift {x : WithBot ℝ} {n : ℕ} {b g : ℝ} :
    x + b ≤ n * (g : WithBot ℝ) ↔ x ≤ ↑(n * g - b) := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := b)) (x := x),
    ← WithBot.coe_add, sub_add_cancel, WithBot.coe_mul, WithBot.coe_natCast]

variable [ScoreAPI]

include h hp side ab

theorem score {α : Type} [Finite α] (A : Format X α)
    {t : Ω → α → K} (ht : ∀ i, (fun x => t x i) ∈ R)
    {σ : Ω → α → ℝ} (hs : ∀ x, A.LocalSum (σ x))
    (harm : ∀ i, (fun x => σ x i) ∈ J.h)
    {g : Ω → ℝ} (hg : HasBound g)
    (le : ∀ x, p.score A (t x) (σ x) ≤ g x) :
    p.score A (t J.center) (σ J.center) ≤ J.source g := by
  rw [← Format.map_id (A := A)]
  apply (hp.score.sector id _ (hs _) _).mpr
  intro ι _ _ j
  let := Fintype.ofFinite ι
  let b (x) := ∑ᶠ i, σ x (j i)
  have hb : b ∈ J.h := by
    have eqn : b = ∑ i, (fun x => σ x (j i)) := by
      ext; simp [b, finsum_eq_sum_of_fintype]
    rw [eqn]
    exact J.h.sum_mem (fun _ _ => harm _)
  let u x := (A.sector j).indicator fun k => ∏ᶠ i, t x (k i)
  have hu k : (fun x => u x k) ∈ R := by
    by_cases hk : k ∈ A.sector j
    · have eqn : (fun x => u x k) = ∏ i, (fun x => t x (k i)) := by
        ext; simp [u,hk,finprod_eq_prod_of_fintype]
      rw [eqn]
      exact R.prod_mem (fun _ _ => ht _)
    · simp only [u, Set.indicator_of_notMem hk]
      exact R.zero_mem
  rw [shift]
  change _ ≤ (↑(_ * _ - b J.center) : WithBot ℝ)
  rw [← J.harmonic hb, ← Mean.const_mul, ← Mean.sub]
  apply h.price hp side ab _ hu ((hg.const_mul _).sub (J.bounded hb))
  intro x
  have le' : p.score (A.map id) (t x) (σ x) ≤ g x := by
    rw [Format.map_id]; exact le _
  exact shift.mp ((hp.score.sector id _ (hs x) _).mp le' j)

theorem total {α : Type} (A : Format X α)
    {t : Ω → α → K} (ht : ∀ i, (fun x => t x i) ∈ R)
    {σ : Ω → α → ℝ} (hs : ∀ x, A.LocalSum (σ x))
    (harm : ∀ i, (fun x => σ x i) ∈ J.h)
    {g : Ω → ℝ} (hg : HasBound g)
    (le : ∀ x, p.total ⟨A,σ x,hs x⟩ (t x) ≤ g x) :
    p.total ⟨A,σ J.center,hs _⟩ (t J.center) ≤ J.source g := by
  simp only [Price.total, iSup_le_iff, ← wExtend_coe, wExtend_le] at le ⊢
  intro b hb
  exact h.score hp side ab _ (t := fun x (i : b) => t x i)
    (fun _ => ht _) (fun x => (hs x).pull _) (fun _ => harm _) hg
    (fun x => le x b hb)

end OAI.NumberTheory.Langlands.JensenTest.AC
