module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lapel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse

/-!
# Spectated termwise challengers give a multiplier matrix

A per-year calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

open Supply

variable {I J : Type} [Fintype J]
  {M : Machine I} {i : I}
  {p q : Pkt (M.N i) Grade}
  {A B D : J → Tokens} {X Y E : J → M.N i}
  (a : Dial M i p A (fun j => X j ⊗ₒ E j))
  (b : Dial M i q B (fun j => Y j ⊗ₒ E j))
  (f : ∀ j, (M.bench i).Arr (X j) (M.V i (D j) ⊗ₒ Y j))

/-- Insert a payload on each term, carrying its spectator. The resulting matrix
acts through those insertions (component equation); damage adds with spectator ranks. -/
theorem Dial.write_diagonal
    (exactDegree : ∀ j, deg (A j) + deg (D j) = deg (B j))
    {o : Lamp (M.bench i)} (ho : o.Full) :
    let g := a.write b (D := D) (fun j => Payload.wr (M.bench i).A (f j) (E j)) exactDegree
    let t := fun j => Payload.act (M.bench i).A (f j)
      ((M.book i).mul (A j) (D j) (B j))
    (∀ j, (a.lapelCord o).incl j ≫ₐ o.eye.map (M.fire i g) =
      o.eye.active.wr (o.eye.map (t j)) (E j) ≫ₐ (b.lapelCord o).incl j) ∧
    o.damage (M.fire i g) = ∑ j, o.damage (t j) * (M.bench i).rank (E j) := by
  intro g t
  let w := ho.runs.some
  have h : (a.lapel w).Arrow (b.lapel w)
      (fun j => o.eye.map (t j)) (o.eye.map (M.fire i g)) :=
    Dial.Writes.lapel (a.writes_write ..) w
  refine ⟨(Lamp.coil_arrow ..).mp h, ?_⟩
  simp only [Lamp.damage, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact (o.film.iso (h.ker.obj_iso).some).symm.trans (ho.mix_ν ..)
  · exact (o.film.iso (h.range.quot_iso).some).symm.trans (ho.mix_ν ..)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
