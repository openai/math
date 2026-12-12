module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Propagate
import OAI.NumberTheory.Transcendence.Exponential.ME.Invariant
import OAI.NumberTheory.Transcendence.Exponential.ME.RankProof

/-! # Completing the obstruction via the valence bound

Count zeros of the Wronskian across all our Galois orbits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

theorem obstruction (D : DenTheorem) {θ : ℂ} (hθ : θ ≠ 0) (S : Seed θ) :
    Obstruction θ := by
  refine ⟨1, one_pos, S.V, ?_⟩
  filter_upwards [order_certificate, S.eventual_ready D] with p hp ready Q hd
  obtain ⟨R, w, F, hw, hF, ho⟩ := hp Q hd.nz

  let level (i : Fin p.depth) := p.depth + i.val
  have pos i : 0 < level i := by unfold level; omega
  have rd i := ready (level i) (by unfold level; omega) (by unfold level; omega) (pos i)
  let T (i : Fin p.depth) := S.orbit (pos i)
  let N (i : Fin p.depth) := S.target p (pos i)

  choose g hg using fun t : (i : Fin p.depth) × ↥(T i) =>
    S.orbit_realized t.2.property
  let z t := (S.base.step (g t)).z
  have mem t : S.base.tup (g t) ∈ T t.1 := by rw [hg]; exact t.2.property
  have inj : Function.Injective (j ∘ z) := by
    rintro ⟨i,X⟩ ⟨i',X'⟩ e
    dsimp only [Function.comp_apply, z] at e
    rw [Point.step_j S.hs, Point.step_j S.hs, hg, hg] at e
    obtain ⟨he, he'⟩ := S.orbit_unique X.property X'.property e
    obtain rfl : i = i' := Fin.ext (Nat.add_left_cancel he)
    obtain rfl : X = X' := Subtype.ext he'
    rfl

  have count := sum_orders_le F hF z inj
    (fun t => Seed.orbit_regular (rd _).good (mem t)) (fun t => R * N t.1) (by
      intro t
      refine (ho _ (S.frame_ne hθ (g t)) (some (z t)) (N t.1) (rd _).large fun r hr => ?_).2
      refine ⟨holo_testFn _ _ _, ?_⟩
      exact Seed.orbit_order (rd _).good (mem t) Q r (N t.1)
        (Seed.high_vanish (rd _) hd hr))
  rw [Fintype.sum_sigma] at count
  refine hw.not_ge (le_trans ?_ count)
  calc
    _ = ∑ _i : Fin p.depth, R*(p.k*p.depth) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (S.target_total p (pos i))

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
