module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Looking at kernels and ranges of split slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac


open Dust

variable {N D : Ac} [Abel D] (F : AF N D) {X Y Z : N}

theorem ker_arrow {f : Mor X Y} {g : Mor X Z} (e : ArrowEq f g) :
    (F.map f).ker = (F.map g).ker := by
  cases e.tgt; cases e.eq; rfl

theorem range_arrow {f : Mor X Z} {g : Mor Y Z} (e : ArrowEq f g) :
    (F.map f).range = (F.map g).range := by
  cases e.src; cases e.eq; rfl

theorem same_kernel (f : Mor X Y) (g : Mor X Z)
    (u : Mor Y Z) (d : Mor Z Y) (h : f ≫ₐ u = g) (i : g ≫ₐ d = f) :
    (F.map f).ker = (F.map g).ker := by
  apply le_antisymm
  · rw [← h, F.map_seq]
    exact Mor.ker_le_seq ..
  · rw [← i, F.map_seq]
    exact Mor.ker_le_seq ..

variable {p : Slice X}

theorem idempotent (hp : p.Split) : p.proj ≫ₐ p.proj = p.proj := by
  unfold Slice.proj
  rw [Mor.seq_assoc, ← Mor.seq_assoc p.up, hp, Mor.aid_seq]

theorem compl_idempotent (hp : p.Split) :
    (aid X - p.proj) ≫ₐ (aid X - p.proj) = aid X - p.proj :=
  Mor.Idem.compl (idempotent hp)

theorem view_compl (hp : p.Split) :
    (F.map (aid X - p.proj)).range = (F.map p.down).ker ∧
    (F.map (aid X - p.proj)).ker = (F.map p.up).range := by
  have i : (F.map p.proj).Idem := by rw [Mor.Idem, ← F.map_seq, idempotent hp]
  rw [F.map_sub, F.map_aid, i.range_compl, i.ker_compl]
  constructor
  · exact same_kernel F _ _ p.down p.up
      (by rw [Slice.proj, Mor.seq_assoc, hp, Mor.seq_aid]) rfl
  · apply le_antisymm
    · rw [Slice.proj, F.map_seq]
      exact Mor.range_seq_le ..
    · have e : p.up ≫ₐ p.proj = p.up := by
        rw [Slice.proj, ← Mor.seq_assoc, hp, Mor.aid_seq]
      rw [← e, F.map_seq]
      exact Mor.range_seq_le ..

/-- When signed and column projectors coincide, negative glazing uses identity. -/
theorem kernel_unit {q : Slice X} (hp : p.Split) (h : q.proj = p.proj) :
    (F.map (p.proj ≫ₐ q.down)).ker = (F.map p.proj).ker := by
  refine same_kernel F _ _ q.up q.down ?_ rfl
  rw [Mor.seq_assoc, ← Slice.proj, h, idempotent hp]

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
