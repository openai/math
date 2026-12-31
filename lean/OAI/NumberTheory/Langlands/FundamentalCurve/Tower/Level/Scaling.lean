module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Uniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Part
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-!
# Scaling by sandwich with deep isogenies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


variable [HaveCompact] [B.Valid] [T.Valid] [TotalOnKit B.R]

-- TEMP until AddMap.isTorsion
omit [HaveCompact] in
private theorem mapTor {R S : Arith} (m : AddMap R S) (X) [h : IsTorsion X] :
    IsTorsion (m.c X) :=
  ⟨(m.g.map_isZero h.zero).of_iso (m.fiber.app X)⟩

attribute [local instance] mapTor

/-- Sandwich the total degree of the tensor between two bounds,
both supported on V (for the upper bound, even after applying m).
We will apply this with identity and with a jet. -/
private theorem sandwich (V : Finset (Option Nat.Primes)) (t : ℝ)
    (u : L.H.Isogeny) (X) [IsTorsion X]
    (m : AddMap L.H L.H) (d : L.CompactPt → L.H.DepthTest) (c : ℝ)
    (rd : ∀ x, (d x).Readings (fun s Y => x.trace (m.c Y) s))
    (total : ∀ Y [IsTorsion Y], L.H.deg (m.c Y) = c * L.H.deg Y)
    (onV : L.On V (m.c u.loss))
    (lower : ∀ x, x.label ∈ V → (d x).Lower u t) :
    u.rank * L.truncated V (m.c X) t ≤ c * L.H.deg (u.loss ⊗ₒ X) ∧
    c * L.H.deg (u.loss ⊗ₒ X) ≤ u.rank * L.part V (m.c X) := by
  rw [← total]
  constructor
  · rw [← L.truncated_eq_mul V _ _ _ _ (fun x hx => (rd x).deep_tensor (lower x hx) X)]
    exact (L.truncated_le_part V _ t).trans ((L.part_size V).le_deg _)

  · -- Still on V with bundle cover on second coordinate
    obtain ⟨Y,p,hy,hp⟩ := L.H.cover' X
    let : IsBundle Y := ⟨hy⟩
    have hyV : L.On V (m.c (u.loss ⊗ₒ Y)) := by
      apply onV.scaled (L.H.rk Y)
      · rw [total, total, (IsBoundedSize.degree L.H).tensor_right, mul_left_comm]
      · exact L.part_eq_mul V _ _ _ (fun t x _ =>
          ((rd x).spectator t u.loss Y).trans (mul_comm ..))
    have hxV : L.On V (m.c (u.loss ⊗ₒ X)) :=
      hyV.epic (m.exactC.map_epic ((L.H.rightExact_left u.loss).map_epic hp))
    rw [hxV]
    have hq : L.part V (m.c (u.loss ⊗ₒ X)) ≤ L.part V (m.c (u.tgt.obj ⊗ₒ X)) :=
      (L.part_size V).le_of_epic (m.exactC.map_epic
        ((L.H.rightExact_right X).map_epic u.f.range.proj_epic))
    refine hq.trans_eq (L.part_eq_mul V _ _ _ fun t x _ => ?_)
    rw [Isogeny.rank, Bundle.rank_eq_rk]
    exact ((rd x).spectator t).left ((rd x).read t) u.tgt.obj X

namespace Bench

variable {L} [SlopeKit B.R] [Spot B.R] [TraceReading B.R]
variable {D : Set L.Sweep} (hb : L.Bench D)
include hb


private theorem inequalities (v : Option Nat.Primes)
    (X) [IsTorsion X] (t : ℝ) :
    let V : Finset (Option Nat.Primes) := {v, none}
    ∀ s ∈ D, s.factor * L.truncated V X t ≤ L.part V (s.jet.c X) ∧
      L.truncated V (s.jet.c X) t ≤ s.factor * L.part V X := by
  intro V
  refine hb.refines (fun s => s.factor * L.truncated V X t ≤ L.part V (s.jet.c X) ∧
      L.truncated V (s.jet.c X) t ≤ s.factor * L.part V X) ?_ ?_
  · rintro s _ a _ b _ sp ⟨al,au⟩ ⟨bl,bu⟩
    obtain ⟨f,g,h⟩ := sp.short X
    rw [sp.factor, add_mul, add_mul, (L.part_size V).add h]
    exact ⟨add_le_add al bl, (L.truncated_short V h t).trans (add_le_add au bu)⟩
  intro z
  obtain ⟨U,hU,δ,hd,h⟩ := hb.deep v z t
  refine ⟨U,hU,δ,hd,fun s hs ht => ?_⟩
  obtain ⟨u,pos,hu,hj⟩ := h s hs ht
  obtain ⟨lo,hi⟩ := L.sandwich V t u X (Map.id L.H).toAddMap _ 1
    (fun x => x.test_readings) (fun Y _ => (one_mul _).symm) hu.onV hu.lower
  rw [one_mul] at lo hi
  change u.rank * L.truncated V X t ≤ _ at lo
  change _ ≤ u.rank * L.part V X at hi

  have ss := hb.sound s hs
  obtain ⟨lo',hi'⟩ := L.sandwich V t u X s.jet
    (fun x => x.test.pull s.jet) _ ss.jet_readings ss.total
    (hj.onV.epic (u.mapLoss s.jet).hom_epic)
    (fun x hx => (x.test.pull_lower ..).mpr (hj.lower x hx))
  constructor
  · rw [← mul_le_mul_iff_right₀ pos, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left lo ss.factor).trans hi'
  · rw [← mul_le_mul_iff_right₀ pos, mul_left_comm u.rank s.factor]
    exact lo'.trans (mul_le_mul_of_nonneg_left hi ss.factor)

private theorem compact (s : L.Sweep) (hs : s ∈ D) (v) (X) [IsTorsion X] :
    L.compactLength v (s.jet.c X) = s.factor * L.compactLength v X := by
  have eq (w) :
      L.part {w,none} (s.jet.c X) = s.factor * L.part {w,none} X :=
    le_antisymm
      (le_of_tendsto' (L.tendsto_truncated ..) fun n => (hb.inequalities w X n s hs).2)
      (le_of_tendsto' ((L.tendsto_truncated ..).const_mul _) fun n => (hb.inequalities w X n s hs).1)
  have h := eq none
  simp [part] at h
  rcases eq_or_ne v none with rfl|hne
  · exact h
  · simpa [part, hne, mul_add, h] using eq v


private theorem transverse (s : L.Sweep) (hs : s ∈ D) (X) [IsTorsion X] :
    L.transverse (s.jet.c X) = s.factor * L.transverse X := by
  simp_rw [transverse_eq, (hb.sound _ hs).total, hb.compact _ hs, tsum_mul_left, mul_sub]

theorem scales (s : L.Sweep) (hs : s ∈ D) : s.Scales where
  compact := hb.compact s hs
  transverse := hb.transverse s hs
  rat := s.jet.rat
  compact_pole hf v := by
    have := hf.domainTorsion
    exact ((L.isBoundedSize_compactLength v).iso (s.jet.lossIso hf).symm).symm.trans
      (hb.compact s hs _ _)
  transverse_pole hf := by
    have := hf.domainTorsion
    exact (L.transverse.isTorsionSize.iso (s.jet.lossIso hf).symm).symm.trans
      (hb.transverse s hs _)
  exhaust {V} u hu := by
    have h : L.On V (s.jet.c u.loss) :=
      hu.scaled _ ((hb.sound s hs).total _) (by
        simp_rw [part, hb.compact _ hs, Finset.mul_sum])
    exact h.epic (u.mapLoss s.jet).symm.hom_epic
  pure {u} hu := by
    unfold Pure at *
    rw [L.transverse.isTorsionSize.iso (u.mapLoss s.jet), hb.transverse s hs, hu, mul_zero]

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
