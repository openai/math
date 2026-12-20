module

public import OAI.NumberTheory.ShaFiniteness.Cross.Cost
public import OAI.NumberTheory.ShaFiniteness.Cross.Readout
public import OAI.NumberTheory.ShaFiniteness.FS.MaskDef

public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable [TapeTheory] [FlagTheory.{1}]

namespace FS.Dose
variable {D : Script} {S : FS D} {p : Nat.Primes} (R : S.Dose p) (s : S.menu)

/-- Propagation data for all masks at given digit width `d`, auxiliary prime `q`, and bar
duration `P`. We use a **single-digit** tape, comparing to states by vertical readout.
Consequently there are no limit terms in the signal bound, and only a simple rounding error
in the budget bound. -/
structure Report (q : Nat.Primes) (d P : ℝ) where
  flag : (S.slot s).obj.Cut → F (S.V d).obj.Cut
  penalty : (S.slot s).obj.Cut → FinEmb D.K p → ℝ
  simple {M} : S.Mask s M → Simple (flag M)
  good {M} : S.Mask s M → ∀ t, (S.V d).Good (cut (flag M) t)
  near {M} : S.Mask s M →
    dist (flag M) (pushF (S.readout q d) R.price) ≤ √d * (s.val.width + d)
  mean {M} : S.Mask s M → len (flag M) = d * (len R.price - (s.val.width - len M))
  signal {M} : S.Mask s M → ∀ {A : S.State}, Lives S.cheapLattice A → len A = 0 →
    d * ((∑ v, v.weight * pair (R.Q v) A) + pair (indic M) (pushF (S.realize s) A)) ≤
      pair (flag M) (pushF (S.readout q d) A)
  nonneg {M} : S.Mask s M → ∀ u, 0 ≤ penalty M u
  budget {M} : S.Mask s M →
    (∫ t, -(S.V d).price (cut (flag M) t)) / d + (∑ u, penalty M u) / (2 * D.g) ≤
      R.cost s M + s.val.nu * d
  comparison {M N} : S.Mask s M → S.Mask s N →
    ∀ {k}, R.Fixed k → ∀ u : FinEmb D.K p,
      (∫ t, dist ((S.V d).trace ⟨p,u⟩ P (S.sendMotion d k (cut (flag M) t)))
                 ((S.V d).trace ⟨p,u⟩ P (cut (flag N) t))) ≤
        d * (dist (R.bar s u P (((S.slot s).vert (Op.gate k)).map M)) (R.bar s u P N) +
          penalty M u + penalty N u)

end FS.Dose

class CrossTheory : Prop where
  report {D : Script} {S : FS D} {p} (R : S.Dose p) (s : S.menu)
      {q} (hne : q ≠ p) {d P} (hd : 0 < d) (hP : 0 < P) :
    Nonempty (R.Report s q d P)

namespace FS.Dose
variable [CrossTheory] {D : Script} {S : FS D} {p : Nat.Primes} (R : S.Dose p)

theorem cost_nonneg {s} {M} (hM : S.Mask s M) : 0 ≤ R.cost s M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq⟩ := exists_ne p
  let d := ε / s.val.nu
  have hd : 0 < d := div_pos hε s.val.nu_pos
  obtain ⟨P⟩ := CrossTheory.report R s hq hd zero_lt_one
  rw [← show s.val.nu * d = ε from mul_div_cancel₀ _ s.val.nu_pos.ne']
  refine le_trans (add_nonneg (div_nonneg (MeasureTheory.integral_nonneg ?_) hd.le)
    (div_nonneg (Finset.sum_nonneg fun u _ => P.nonneg hM u)
      (mul_nonneg (by norm_num) D.g_pos.le))) (P.budget hM)
  refine fun t => neg_nonneg.mpr ?_
  have h := (S.neutral d).le (cut (P.flag M) t)
  rwa [(P.good hM t).price, ← WithBot.coe_zero, WithBot.coe_le_coe] at h

end FS.Dose
end OAI.NumberTheory.ShaFiniteness
