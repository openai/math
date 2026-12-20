module

public import OAI.NumberTheory.ShaAV.PV.Sub
public import OAI.NumberTheory.ShaAV.AV.Group
public import OAI.NumberTheory.ShaAV.Torus.API
import OAI.NumberTheory.ShaAV.Poincare.Torsion
import OAI.NumberTheory.ShaAV.Poincare.Irreducible
import OAI.NumberTheory.ShaAV.PV.Compact
import OAI.NumberTheory.ShaAV.PV.Proper

/-!
# Subvarieties as AVs

An irreducible closed subgroup of an abelian variety is again an abelian variety.
-/

@[expose] public section
noncomputable section

namespace SAV.AV

variable (X : AV)

/-- Property of being an abelian subvariety. -/
structure GoodSubgroup (H : AddSubgroup X) : Prop where
  closed : X.IsClosed H
  irred : @IsIrreducible X X.top H

variable {X} {H K : AddSubgroup X}

/-- The subvariety as an AV. -/
abbrev GoodSubgroup.av (h : X.GoodSubgroup H) : AV where
  toPV := X.sub h.closed
  add := inferInstanceAs (AddCommGroup H)
  irred := (X.irred_sub h.closed).mpr h.irred
  reg_add :=
    (((X.reg_val h.closed).comp (PV.reg_fst _ _)).add
      ((X.reg_val h.closed).comp (PV.reg_snd _ _))).subtype_mk h.closed
      (fun x ↦ H.add_mem x.1.2 x.2.2)
  reg_neg := (X.reg_val h.closed).neg.subtype_mk h.closed (fun x ↦ H.neg_mem x.2)

theorem GoodSubgroup.reg (h : X.GoodSubgroup H) : h.av.Reg X H.subtype :=
  X.reg_val h.closed

/-- Every closed subgroup contains an abelian subvariety of finite index. -/
theorem exists_goodSubgroup (h : X.IsClosed H) :
    ∃ K : AddSubgroup X, K ≤ H ∧ X.GoodSubgroup K ∧ K.relIndex H ≠ 0 := by
  letI := X.top
  haveI := X.noetherian
  obtain ⟨K, hK, hc, hi, hf⟩ := exists_irreducible_finite_relIndex
    (fun x ↦ ((PV.Reg.const X X x).sub (PV.Reg.id X)).continuous)
    (fun y ↦ ((PV.Reg.id X).sub (PV.Reg.const X X y)).continuous)
    H h
  exact ⟨K, hK, ⟨hc, hi⟩, hf⟩

theorem isClosed_sup (h : X.IsClosed H) (k : X.IsClosed K) :
    X.IsClosed (H ⊔ K : AddSubgroup X) := by
  letI := X.top
  letI := (X.prod X).top
  have : (↑(H ⊔ K) : Set X) =
      (fun z : X × X ↦ z.1 + z.2) '' (Prod.fst ⁻¹' H ∩ Prod.snd ⁻¹' K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, e⟩ := AddSubgroup.mem_sup.mp hx
      exact ⟨(u, v), ⟨hu, hv⟩, e⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, e⟩
      exact AddSubgroup.mem_sup.mpr ⟨u, hu, v, hv, e⟩
  rw [this]
  exact X.reg_add.isClosed_image
    ((h.preimage (X.reg_fst X).continuous).inter (k.preimage (X.reg_snd X).continuous))

variable [TorusKit]

theorem eq_top_of_torsion_le (h : X.IsClosed H)
    (ht : ∀ m : ℕ, X.torsion (2 ^ m) ≤ H) : H = ⊤ :=
  SetLike.coe_injective (X.dense_torsion 2 (by decide) _ h fun m _ hx ↦ ht m hx)

/-- Proper abelian subvarieties have strictly less 2-torsion. -/
theorem GoodSubgroup.card_lt (h : X.GoodSubgroup H) (hne : H ≠ ⊤) :
    Nat.card (h.av.torsion 2) < Nat.card (X.torsion 2) := by
  have hk : Finite H.subtype.ker := by
    rw [H.subtype.ker_eq_bot H.subtype_injective]
    infer_instance
  contrapose! hne
  apply eq_top_of_torsion_le h.closed
  intro m
  rw [← H.range_subtype]
  exact pow_torsion_le_range _ hk (h.av.nsmul_surjective 2 (by decide))
    (X.torsion_finite 2) hne m

end SAV.AV
