module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Palette
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.OperationSemantics
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.UniformCost

/-!
# Selecting a color along a palette

Extracts an argument from `LouverRaw`. See also `OperatorBounds.Louver.JetFactorization`
for a through-origin metric space reindexing using eventual agreement.
Here all transfer needed is at PP level.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice TensorArrays Filter

namespace Palette

variable {ι J : Type} {F : Pod ι} (d : J → Bulk ι) (X : J → Frame ι)

private lemma carry {p q} (h : p =ᶠ[F.b.U] q) (a : Series X) (t : At F d X p a) : At F d X q a := by
  obtain ⟨L,k,b⟩ := t.clay.bound
  refine ⟨FitsClay.of_bound (fun _ _ => InMat.top) (L:=L) (k:=k) ?_, fun _ => InMat.top⟩
  filter_upwards [b,h] with i bi e
  exact (congrArg (fun j => Bound (F.C.step i) (d j i) L k (a j i).clay) e).mp bi

private lemma volume [OperatorBounds] {p q} (h : p =ᶠ[F.b.U] q) (a : Series X)
    (t : At F d X p a) (s : At F d X q a) :
    vol (t.lat F.C) = vol (s.lat F.C) := by
  rw [t.vol_lat F.C t.clay.std, s.vol_lat F.C s.clay.std]
  refine OAI.Analysis.trim_congr ?_
  filter_upwards [h] with i hi
  exact congrArg (fun j =>
    (F.C.wheel i).tally ((a j i).pack (a j i).clay.std) / d j i) hi

private lemma change {p q} (h : p =ᶠ[F.b.U] q) : Switch F d X p q where
  tray := carry d X h
  volume a t := volume d X h a t _
  calls a b t s := by
    let m := F.C.mood
    funext r
    rw [call_eq_gap, call_eq_gap, gap, gap,
      ← TensorArrays.Tray.lat_scale _ s _ (m.cash_ne _) (m.cash_mem _) (m.tendsto_cash _),
      ← TensorArrays.Tray.lat_scale _ (carry d X h b s) _ (m.cash_ne _) (m.cash_mem _) (m.tendsto_cash _),
      ← TensorArrays.Tray.lat_join, ← TensorArrays.Tray.lat_join]
    exact congrArg₂ (· - ·)
      (volume d X h (fun j i =>
        ((b j i).scale (m.cash (-r) i) (m.cash_ne _ _)).join (a j i)) _ _)
      (volume d X h a t _)

end Palette

public theorem paletteLaw : PaletteLaw :=
  fun F d X => {
    change := fun _ _ => Palette.change d X
    budget := by
      intro _ p a h
      choose L k b using h
      obtain ⟨l,hl⟩ := (Set.finite_range L).bddAbove
      obtain ⟨n,hn⟩ := (Set.finite_range k).bddAbove
      exact ⟨l, n, fun i => (b (p i) i).mono (F.C.step_pos i) ((d _).pos i)
        (hl (Set.mem_range_self _)) (hn (Set.mem_range_self _))⟩
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
