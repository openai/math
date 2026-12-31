module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Stats
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Endgame

/-!
# Numerical level of the width obstruction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Endgame

open FinLaw Filter

variable {I K C L S Hist B : Type} [Fintype I] [Fintype K] [Finite C] [Nonempty C]

lemma reroll [DecidableEq I] (f : (I → C) → ℝ) (i : I) :
    (unif (I → C)).expect (fun ξ => (unif C).expect (fun u => f (Function.update ξ i u))) =
      (unif (I → C)).expect f := by
  let p := fun _ : I => unif C
  rw [unif_pi]
  exact (expect_update_pi p i (p i) f).symm.trans (by rw [Function.update_eq_self])

/-- Trial: it suffices to check energy estimates pointwise. We need:
* starting lower bound for energy `E`, each tuple of corners, averaged over answers;
* cap and charge inequalities for individual corner and answer tuples;
* energy increment paying row charge, for each answer tuple and each choice of corners other
  than the rerolled one. Only need to prove this estimate eventually in battery `b`, since
  we'll just take a sufficiently large one.

`w` are row charges in individual sectors, `a` the charge contribution we earn from each row. -/
lemma trial [DecidableEq I] [Finite L]
    {q : Params} {t : Stats L} (hq : q.Valid) (ht : t.Good q)
    (hI : q.R = Fintype.card I) (hK : q.K = Fintype.card K)
    (Λ : FinLaw S) (w : I → S → ℝ) (hw : ∀ i s, |w i s| = 1)
    (F : Filter B) [F.NeBot]
    (len : Hist → ℕ) (start : Hist) (next : Hist → I → Bool → Hist)
    (hstart : len start = 0) (hnext : ∀ h i b, len (next h i b) = len h + 1)
    (W : (I → C) → (I × K → L) → ℝ)
    (E : B → Hist → (I → C) → (I × K → L) → ℝ)
    (a : B → Hist → (I → C) → (I × K → L) → I → ℝ)
    (init : ∀ b ξ, 0 ≤ (t.iid _).expect (E b start ξ))
    (bounds : ∀ b h ξ l, l ∈ (t.iid _).support →
      ∃ d : ℝ,
        E b h ξ l + d ^ 2 / 2 ≤ (√(t.V l) + |t.σ l|) * (√q.R + d) ∧
        q.H ^ 6 * √q.R * (W ξ l - 2 * q.H * (2 * √(len h) + d)) ≤
          (∑ i, a b h ξ l i) + 2 * t.mismatch q Λ w l * (√q.R + d))
    (pay : ∀ h i ξ l, l ∈ (t.iid _).support → ∀ᶠ b in F,
      (unif C).expect (fun u =>
        let ζ := Function.update ξ i u
        2 * E b h ζ l + a b h ζ l i -
          E b (next h i false) ζ l - E b (next h i true) ζ l) ≤
        16 + 8 * (t.V (fun k => l (i,k)) + t.σ (fun k => l (i,k)) ^ 2)) :
    ∃ ξ, (t.iid _).expect (W ξ) < √q.R / q.H := by
  let joint := (unif (I → C)).prod (t.iid (I × K))
  suffices joint.expect (Function.uncurry W) < √q.R / q.H by
    rw [expect_prod] at this
    by_contra! hlo
    exact this.not_ge (le_expect _ fun ξ _ => hlo ξ)
  refine increment hq.hH hI hq.R_pos _ F len start next hstart hnext
    (fun b h => joint.expect fun z => E b h z.1 z.2)
    (fun b h i => joint.expect fun z => a b h z.1 z.2 i) ?_ ?_ ?_
  · intro b
    rw [expect_prod]
    exact expect_nonneg _ fun ξ _ => init b ξ
  · intro b h
    let err (z : (I → C) × (I × K → L)) := q.H ^ 4 * q.R +
      8 * q.H ^ 24 * (t.V z.2 + t.σ z.2 ^ 2 + t.mismatch q Λ w z.2 ^ 2)
    have he : joint.expect err ≤ 2 * q.H ^ 4 * q.R := by
      rw [expect_prod]
      exact expect_le _ fun _ _ => ht.total_err hq hI hK Λ w hw
    have point (z) (hz : z ∈ joint.support) :
        4 * q.H ^ 12 * E b h z.1 z.2 ≤ err z ∧
        q.H ^ 6 * √q.R * W z.1 z.2 + 4 * q.H ^ 12 * (E b h z.1 z.2 - len h) ≤
          (∑ i, a b h z.1 z.2 i) + err z := by
      rw [support_prod, Finset.mem_product] at hz
      obtain ⟨_, hcap, hcharge⟩ := bounds b h _ _ hz.2
      exact combine hq.hH hq.R_pos.le (ht.V_nonneg _) (by positivity) hcap hcharge
    constructor
    · apply le_trans _ he
      rw [← expect_const_mul]
      exact expect_mono _ fun z hz => (point z hz).1

    · apply le_trans _ (add_le_add (le_refl _) he)
      rw [← joint.expect_const (len h), ← expect_sub, ← expect_const_mul, ← expect_const_mul,
        ← expect_add, ← expect_sum, ← expect_add]
      exact expect_mono _ fun z hz => (point z hz).2
  · intro h i
    have all := fun ξ => eventually_all.mpr (fun l => eventually_all.mpr (pay h i ξ l))
    filter_upwards [eventually_all.mpr all] with b hb
    rw [← sub_le_iff_le_add', ← sub_sub, ← expect_const_mul, ← expect_add, ← expect_sub,
      ← expect_sub, expect_prod']
    apply le_trans _ (ht.row_err hq hK i)
    refine expect_mono _ fun l hl => ?_
    rw [← reroll _ i]
    exact expect_le _ fun ξ _ => hb ξ l hl

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Endgame
