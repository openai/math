module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Gauges on disjoint support

To compare passive kernels through gauges on two disjoint regions, it is
enough to carry one kernel to the other **once**. Then `Swivel` holds,
so one also has the comparisons after independent rotations. In
particular, one can rebase the gauges to supports convenient for the
actor stage.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

variable {S E : Ac} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store} {d : Stored T A}
  {X Y X' Y' : S}

private theorem move_le (d : Stored T A) (hf : F.Exact) (m : T.Move)
    {f : Mor (F X) (F Y)} {U : Sb X} {V : Sb Y}
    (h : f.push (F.sub U) ≤ F.sub V) :
    (d.move m f).push (F.sub U) ≤ F.sub V := by
  rw [hf.sub_eq_ker_proj V, AF.sub, ← Mor.range_seq, Mor.range_le_ker_iff] at h ⊢
  rw [← d.move_passive m, ← d.move_passive m V.proj,
    ← d.move_seq, ← d.move_seq, h, d.move_zero]

private theorem move_eq (d : Stored T A) (hf : F.Exact) (m : T.Move)
    (f : IsoA (F X) (F Y)) {U : Sb X} {V : Sb Y}
    (h : f.hom.push (F.sub U) = F.sub V) :
    (d.move m f.hom).push (F.sub U) = F.sub V := by
  refine le_antisymm (move_le d hf m h.le) ?_
  change _ ≤ (d.moveIso m f).hom.push _
  rw [IsoA.push_eq_pull, ← Mor.push_le_iff]
  apply move_le d hf
  exact Mor.push_le_iff.mpr (by rw [← f.push_eq_pull, h])

/-- It suffices to check the kernel agreement on one choice of gauges. -/
theorem swivel_once (hf : F.Exact)
    {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}
    {r s : T.Region} (hrs : Disjoint r s) (hr : d.Supports r α.hom) (hs : d.Supports s β.hom)
    {U : Sb (X ⊗ₒ Y)} {V : Sb (X' ⊗ₒ Y')}
    (h : (A.map α.hom β.hom).push (F.sub U) = F.sub V) :
    Swivel d α β (F.sub U) (F.sub V) where
  test i j dj := by
    obtain ⟨k, left, right⟩ := T.glue (r := r) (dj.mono (T.act_le ..) (T.act_le ..))
    rw [← hr left, ← hs (right.mono hrs.le_compl_left), ← d.move_map]
    exact move_eq d hf k (A.mapIso α β) h

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
