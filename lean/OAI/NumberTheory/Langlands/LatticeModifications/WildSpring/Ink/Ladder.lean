module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Step

/-!
# Iterating the tower step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring

open Polynomial IntermediateField IsUltrametricDist

variable {k K : Type} [Field k] [NormedField K] [Algebra k K]
    [IsUltrametricDist K]

open TopologicalSpace Filter

theorem Ink.ladder [IsAlgClosed K] [SeparableSpace K] (I : Ink k K)
    {τ : K} (h₀ : 0 < ‖τ‖) (h₁ : ‖τ‖ < 1)
    (hd : Dense {x : K | IsAlgebraic k⟮τ⟯ x})
    {s : K} {d : ℕ+} (hs : s ^ (d : ℕ) = τ) :
    ∃ p : ℕ → Post k τ, (p 0).t = s ∧ (p 0).den = d ∧
      (∀ n, ∃ f : k[X], aeval (p (n+1)).t f = (p n).t) ∧
      (∀ e : ℕ+, ∀ᶠ n in atTop, e ∣ (p n).den) ∧
      ∀ x : K, ‖x‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ n, ∃ g : k[X], ‖x - aeval (p n).t g‖ < ε := by
  classical
  let A := {x : K | IsAlgebraic k⟮τ⟯ x}
  have : Nonempty A := ⟨⟨s,root_alg hs⟩⟩
  let a : ℕ → K := Subtype.val ∘ denseSeq A
  have da : DenseRange a :=
    hd.denseRange_val.comp (denseRange_denseSeq A) continuous_subtype_val
  let b n := if ‖a n‖ ≤ 1 then a n else s
  have hs' := root_bounds hs h₀ h₁
  have hb n : b n ∈ A ∧ ‖b n‖ ≤ 1 := by
    unfold b
    split
    · exact ⟨(denseSeq A n).2, ‹_›⟩
    · exact ⟨root_alg hs,hs'.2.le⟩
  let fac (n : ℕ) : ℕ+ := ⟨n.factorial,n.factorial_pos⟩
  choose step hsStep using fun (n : ℕ) q ↦
    I.step h₀ h₁ q (hb n.unpair.1).1 (hb n.unpair.1).2 (fac n)
      (show (0 : ℝ) < 1 / ((n.unpair.2 : ℝ) + 1) from by positivity)
  let init : Post k τ :=
    ⟨s,d,hs'.1,hs'.2,by rw [← norm_pow, hs],root_alg hs⟩
  let p : ℕ → Post k τ := Nat.rec init step
  refine ⟨p,rfl,rfl,fun n ↦ (hsStep n (p n)).2.1,fun e ↦ ?_,fun x hx ε hε ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (e : ℕ)] with n hn
    cases n with
    | zero => exact False.elim ((Nat.not_lt_zero _) hn)
    | succ n =>
      refine dvd_trans ?_ (hsStep n (p n)).1
      exact PNat.dvd_iff.mpr (Nat.dvd_factorial e.pos (Nat.le_of_lt_succ hn))
  · obtain ⟨i,hi⟩ := da.exists_dist_lt x (lt_min hε one_pos)
    have hai : ‖a i‖ ≤ 1 := by
      simpa using (IsUltrametricDist.dist_triangle_max (a i) x 0).trans
        (max_le (by rw [dist_comm]; exact (lt_min_iff.mp hi).2.le) (by simpa using hx))
    have db : dist x (b i) < ε := by
      simpa [b,hai] using (lt_min_iff.mp hi).1
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨g,hg⟩ := (hsStep (Nat.pair i j) (p (Nat.pair i j))).2.2
    rw [Nat.unpair_pair, ← dist_eq_norm] at hg
    refine ⟨Nat.pair i j + 1, g, ?_⟩
    rw [← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max x (b i) _).trans_lt (max_lt db (hg.trans hj))

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring
