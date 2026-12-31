module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Preparation
public import OAI.NumberTheory.Langlands.PNT.ChebStep.Price
public import OAI.NumberTheory.Langlands.PNT.OscPNT.Osc
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Brisk
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Plate
import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeVallee
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Hinge

/-!
From D to the dyadic estimate over ℚ.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open FRep _root_.Filter PNT

/-- The constant twist: sharp oscillatory PNT for the trivial character. -/
public lemma constant_law [OscPNT] (g : ChebStep.SharpInput) : Law (ideals ℚ) 1 1 := by
  obtain ⟨ha,hg,-⟩ := g.finite ℚ 1 .one
  rw [ite_eq_left rfl] at ha
  have h := OscPNT.law ha hg
  have eq : primeCoeff (1 : HeckeChar ℚ).euler = 1 := funext HeckeVP.one_atPrime
  rw [Nat.cast_one, eq] at h
  exact Law.of_strong h

public lemma dyadic_of_D [PeriodRings] [GeoAPI] [GoodPrimeTheorem]
    (smooth : LT.Smooth) (D : DGeneral) (h : Law (ideals ℚ) 1 1) : DyadicOverQ := by
  refine via_simple ?_ (fun σ n => h.congr (tate_line σ.toRingHom n).symm)
  intro p _ j X w hs hg hw hn
  obtain ⟨f,i,E,t,C,β,σ,hf,hj,hE,hβ,ht,eq⟩ := prepare j.toRingHom hs hg hw hn
  have err := LT.Brisk.Error_of_D smooth D f hf hj i E t 1 C β Nat.zero_lt_one hβ
    (by simpa only [Nat.cast_one, one_mul] using ht) (σ.comp E.val.toRingHom)
    (plate_family β)
  have hk := toll Cut.tooth_smooth.continuous Cut.tooth_compact
    (integrable_angFT_cost Cut.tooth_compact Cut.tooth_smooth)
  exact (cut_law hk err).congr (eq.mono fun _ e => e.symm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
