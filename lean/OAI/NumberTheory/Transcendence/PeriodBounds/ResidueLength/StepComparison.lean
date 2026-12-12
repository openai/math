module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CappedStates

/-!
# Comparing recentered states and steps

The change-of-law estimate lets us compare a recentered state
to the young counterpart of a step on the same register, even
when the step is capped *only* in its own split group law. Likewise
for the quotient-plus-complement comparison. In the latter case,
when the quotient reading is itself also capped back on the original
register, recentering preserves distances to it up to the same error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {X Y L H : Type}

/-- The set of possible errors in additivity. -/
def carrySet [AddCommGroup X] [AddCommGroup Y] (f : X → Y) : Set Y :=
  Set.range fun p : X × X => f (p.1 + p.2) - f p.1 - f p.2

/-- In D units. -/
def carryCost [AddCommGroup X] [AddCommGroup Y] (f : X → Y) (T : ℝ) : ℝ :=
  2 * T * √(width ↥(carrySet f))

theorem carryCost_le [AddCommGroup X] [AddCommGroup Y] [Finite X]
    {f : X → Y} {N : ℕ} (h : (carrySet f).ncard ≤ 2 ^ N) {T : ℝ} (hT : 0 ≤ T) :
    carryCost f T ≤ 2 * T * √(N * Real.log 2) := by
  have hf : (carrySet f).Finite := Set.finite_range _
  have hp := (Set.ncard_pos hf).mpr (show (carrySet f).Nonempty from Set.range_nonempty _)
  unfold carryCost width
  rw [Nat.card_coe_set_eq, ← Real.log_pow]
  gcongr
  exact_mod_cast h

namespace Glow

variable [Digit] {A : Arena} (G : Glow A)
  [Alphabet X] [Alphabet Y] [Alphabet L] [Alphabet H]
  {l h T : ℝ}

def bilevel (e : X ≃ L × H) (l h : ℝ) : G X :=
  run e.symm (G.tile L l ⊠ G.tile H h)

variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup L] [AddCommGroup H]

theorem record_compare (f : X ≃ Y)
    {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (G.record x) (run f.symm (G.record y)) ≤
      dist x (run f.symm y) + carryCost f T := by
  rw [← dist_run f, ← dist_run f x]
  rw [show f.symm = (invG f : Y ⇝ X) from rfl, run_inv', run_inv']
  exact G.run_estimate hx hy f

theorem record_compare_eq (f : X ≃ Y)
    {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y)
    (hy' : Caps 0 T (run f.symm y)) :
    |dist (G.record x) (run f.symm (G.record y)) - dist x (run f.symm y)| ≤ carryCost f T := by
  rw [← G.dist_record hx hy']
  rw [dist_comm (G.record x), dist_comm (G.record x)]
  refine (abs_dist_sub_le ..).trans ?_
  rw [dist_comm]
  simpa using G.record_compare f hy' hy

variable [Arena.Facts]

theorem dist_record_bilevel (e : X ≃ L × H) {x : A X} (hx : Caps 0 T x)
    (ll : 0 ≤ l) (lu : l ≤ T) (hl : 0 ≤ h) (hu : h ≤ T) :
    dist (G.record x) (G.bilevel e l h) ≤
      dist x (run e.symm (A.anchor L l ⊠ A.anchor H h)) + carryCost e T := by
  have cl : Caps 0 T (A.anchor L l) := caps_anchor A ll lu
  have ch : Caps 0 T (A.anchor H h) := caps_anchor A hl hu
  rw [bilevel, ← G.record_anchor L ll, ← G.record_anchor H hl, ← G.record_pack cl ch]
  exact G.record_compare e hx (cl.pack ch)

theorem dist_record_bilevel_eq (e : X ≃ L × H) {x : A X} (hx : Caps 0 T x)
    (ll : 0 ≤ l) (lu : l ≤ T) (hl : 0 ≤ h) (hu : h ≤ T)
    (hy : Caps 0 T (run e.symm (A.anchor L l ⊠ A.anchor H h))) :
    |dist (G.record x) (G.bilevel e l h)
      - dist x (run e.symm (A.anchor L l ⊠ A.anchor H h))| ≤ carryCost e T := by
  have cl : Caps 0 T (A.anchor L l) := caps_anchor A ll lu
  have ch : Caps 0 T (A.anchor H h) := caps_anchor A hl hu
  rw [bilevel, ← G.record_anchor L ll, ← G.record_anchor H hl, ← G.record_pack cl ch]
  exact G.record_compare_eq e hx (cl.pack ch) hy

theorem dist_record_shift_bilevel (e : X ≃ L × H) {x : A X} {J : ℝ}
    (hx : Caps (-J) T x)
    (ll : -J ≤ l) (lu : l ≤ T) (hl : -J ≤ h) (hu : h ≤ T) :
    dist (G.record (A.shift x J)) (G.bilevel e (l+J) (h+J)) ≤
      dist x (run e.symm (A.anchor L l ⊠ A.anchor H h)) + carryCost e (T+J) := by
  have hJ := hx.shift J
  rw [neg_add_cancel] at hJ
  rw [← A.dist_shift_shift x _ J, ← A.run_shift, A.shift_pack, A.shift_anchor, A.shift_anchor]
  apply G.dist_record_bilevel e hJ <;> linarith

theorem dist_record_shift_bilevel_eq (e : X ≃ L × H) {x : A X} {J : ℝ}
    (hx : Caps (-J) T x)
    (ll : -J ≤ l) (lu : l ≤ T) (hl : -J ≤ h) (hu : h ≤ T)
    (hy : Caps (-J) T (run e.symm (A.anchor L l ⊠ A.anchor H h))) :
    |dist (G.record (A.shift x J)) (G.bilevel e (l+J) (h+J))
      - dist x (run e.symm (A.anchor L l ⊠ A.anchor H h))| ≤ carryCost e (T+J) := by
  have hJ := hx.shift J
  have gJ := hy.shift J
  rw [neg_add_cancel] at hJ gJ
  rw [← A.dist_shift_shift x _ J]
  rw [← A.run_shift, A.shift_pack, A.shift_anchor, A.shift_anchor] at gJ ⊢
  exact G.dist_record_bilevel_eq e hJ (by linarith) (by linarith)
    (by linarith) (by linarith) gJ

end Glow
end OAI.NumberTheory.Transcendence.PeriodBounds
