module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.CropTransfer
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Snow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.ForkClear

/-! Low and high certificates assembled on an emitter reel. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith} [Ambient R] {S : Static} {G I : Type}
    (V : Reel R G) (M : Mount S R) (P : Palette S G I)

/-- The low marker `x` is the sum of `k` and a static marker; second moment bounds. -/
structure Overlay (B : ℝ) : Prop where
  add (g) : P.x g = P.k g + (P.k' + P.cold)
  k (g) : (P.k g).pair (P.k g) ≤ 4 * B^2
  shift : (P.k' + P.cold).pair (P.k' + P.cold) ≤ 4 * B^2

/-- Slot geometry and low reserve certificate. -/
structure Snowy (x : Fork M.r P.toStock) (c B τ : ℝ) : Prop where
  spans (b : Plate) (ok : b.OK) : (V b).Spans b
  night (b : Plate) (ok : b.OK) : (V b).night b ≤ loadFactor c * b.U * b.a^2
  reserve (b : Plate) (ok : b.OK) (κ : ℝ) (pos : 0 < κ) (le : κ ≤ 1) :
    Reserve ((V b).night b) (snow b c B τ κ)
      (fun t => V.rate x.core M.trait b P.k (rise b κ t))

/-- High certificate. -/
structure Radiant (x : Fork M.r P.toStock) (C τ : ℝ) : Prop where
  sensor (b : Plate) (ok : b.OK) (i : I) (bound : C * b.U ≤ τ)
      (d : ℝ → ℝ) (mono : Monotone d) (range : ∀ x, d x ∈ Set.Icc 0 b.a)
      (lip : LipschitzWith 1 d) :
    V.rate x.full M.trait b (P.y i) d ≤ ↑(C * (b.U * b.a^2 + τ / Nat.card I) : ℝ)

variable {V M P} {x : Fork M.r P.toStock} {c B τ : ℝ}

-- Moving the transfer bound to mounted scores.
private theorem lifted {A : Alphabet} (Y : R.Bundle) (r : RankHom (S.Cut A) Y.Cut)
    (hr : r.scale = 1) (V : Reel R G) {b : Plate}
    (h : (V b).Spans b) [Finite G] (hs : Sunshine) (ok : b.OK)
    {κ : ℝ} (pos : 0 < κ) (le : κ ≤ 1)
    (hy : Y.Neutral) (one : Y.rank = 1)
    (X : G → S.Flag A) (Z : S.Flag A)
    (bx : ∀ i, (X i).pair (X i) ≤ B) (bz : Z.pair Z ≤ B)
    (clear : ∀ s, Y.Clear (r (Z.ge s)))
    (bound : Reserve ((V b).night b) c (fun t => V.rate Y r b X (rise b κ t))) :
    Reserve ((V b).night b) (c + (1 + B) * (1 + 20 * Real.pi) * (V b).night b)
      (fun t => V.rate Y r b (fun i => X i + Z) (rise b κ t)) := by
  change Reserve _ _ (fun t => (V b).toll Y (fun i => r.mapScore ((X i).toScore + Z.toScore))
    (rise b κ t))
  simp_rw [RankHom.mapScore_add]
  refine h.transfer hy one hs ok pos le _ _ (fun i => (X i).l2.mapScore _)
    (fun i => ?_) (Z.l2.mapScore _) ?_ clear bound
  · rw [r.pair_mapScore, hr, one_mul]; exact bx i
  · rw [r.pair_mapScore, hr, one_mul]; exact bz

/-- Putting the low and high certificates together. -/
theorem Snowy.blows [Finite G] (h : Snowy V M P x c B τ)
    (hs : Sunshine) (hM : M.Valid) (ho : Overlay P B) (neutral : x.hot.bundle.Neutral)
    (keep : ∀ s, x.core.Clear (M.trait (P.k'.ge s)))
    (cold : ∀ s, x.core.Clear (M.trait (P.cold.ge s)))
    (hc : 0 < c) (hB : 1 ≤ B) (hτ : 0 < τ) {C : ℝ} (budget : lowFactor c ≤ C)
    (high : Radiant V M P x C τ) :
    Blows P (V.rate x.core M.trait) (V.rate x.full M.trait) C B τ where
  packet b ok R κ hr pos le := by
    have bp := lifted x.core (hM.hom P.core) rfl V (h.spans b ok) hs ok pos le
      (Fork.neutral_core neutral) (M.r.rank_tile _) P.k (P.k' + P.cold) ho.k ho.shift
      (Fork.clear_core_add hM neutral keep cold) (h.reserve b ok κ pos le)
    rw [funext ho.add]
    exact (bp R (zero_le_one.trans hr)).trans (EReal.coe_le_coe
      (snowCap ok hc hB hτ pos le (h.night b ok) hr budget))
  keep b ok R hr := by
    refine (h.reserve b ok 1 zero_lt_one le_rfl R (zero_le_one.trans hr)).trans
      (EReal.coe_le_coe ?_)
    refine le_trans ?_ (snowCap ok hc hB hτ zero_lt_one le_rfl (h.night b ok) hr budget)
    have := (h.spans b ok).night_nonneg
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  sensor := high.sensor

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
