module

public import OAI.NumberTheory.Langlands.AFBasic

/-! # Zeroth reading of a slice -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {K D : Ac.{0}} [Abel K]
  {up : AF K D} {dn : AF D K} (p : AI (up.seq dn) (AF.id K))


lemma penny {b c : D} {X V : K} {f : Mor b c}
    (q : Mor c (up X)) (r : Mor X V)
    (S : Sb V) (i : IsoA b (up S.obj))
    (e : f ≫ₐ q ≫ₐ up.map r = i.hom ≫ₐ up.map S.incl) :
    (dn.map f).Monic ∧
    (dn.map f ≫ₐ (dn.map q ≫ₐ (p.app X).hom) ≫ₐ r).range = S := by
  let k := (dn.iso i).trans (p.app S.obj)
  have eq : dn.map f ≫ₐ (dn.map q ≫ₐ (p.app X).hom) ≫ₐ r = k.hom ≫ₐ S.incl := by
    erw [Mor.seq_assoc, ← p.natural,
      ← Mor.seq_assoc (dn.map q), ← dn.map_seq,
      ← Mor.seq_assoc, ← AF.map_seq,
      e, dn.map_seq, Mor.seq_assoc, p.natural,
      ← Mor.seq_assoc]
    rfl
  have h := k.hom_monic.seq S.incl_monic
  rw [← eq] at h
  exact ⟨h.of_seq, by erw [eq,k.hom_epic.range_seq,S.range_incl]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
