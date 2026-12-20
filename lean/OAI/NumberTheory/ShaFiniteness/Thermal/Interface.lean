module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Block
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR

universe u

/-- Register scores and block admissibility for thermal packing.

* `S` is the independent block system indexed here by registers.
* `probe` is the fresh register family (`none` is the root). Copies via `copy j`
  have support on register `j`.
* An admissible block is specified by variance budget `B` (sum of squared weights),
  register count `k`, and a flag `X l` per leg.
-/
structure Input (p : Param) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  S : BlockSystem L
  probe : Option ι → F L
  centered (l) : len (probe l) = 0
  bounded (l) : InCap (-(p.P ^ 2)) (p.P ^ 2) (probe l)
  step (l) : (Set.range (cut (probe l))).Finite
  radius (i) : 1 - 1 / p.P ^ 1000 ≤ dist (probe none) (probe (some i)) ^ 2
  copy : ℕ → RIso L L
  copy_on (j l) : S.On {j} (pushF (copy j) (probe l))
  adm : ℝ → ℕ → (Option ι → F L) → Prop
  eta : ℝ
  eta_pos : 0 < eta
  empty : adm 0 0 (fun _ => 0)
  extend {B k X} {j : ℕ} {w : ℝ} :
    adm B k X → k ≤ j → 0 < w → w ≤ eta → B + w^2 ≤ p.P ^ 2000 →
      adm (B + w^2) (j+1) (fun l => cadd (X l) (dil w (pushF (copy j) (probe l))))
  data {B k X} :
    adm B k X →
    0 ≤ B ∧
    (∀ l, S.On (Set.Iio k) (X l)) ∧
    (∀ l, Capped (X l)) ∧
    ∃ J : F L, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, Real.exp t ∂(displ (X none) J)) ≤ Real.exp (B/2 + p.P ^ 2)

/-- Collision for the fresh family itself. -/
class Packing : Prop where
  collision :
    ∀ {p : Param} {ι : Type} [Fintype ι] [Nonempty ι]
      {L : Type u} [FlagTheory.{u}] [RankLat L] (D : Input p ι L),
    Real.log (Fintype.card ι) ∈ Set.Icc (p.P^95) (p.P^105) →
    ∃ i j : ι, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / p.P ^ 6

end OAI.NumberTheory.ShaFiniteness.Thermal
