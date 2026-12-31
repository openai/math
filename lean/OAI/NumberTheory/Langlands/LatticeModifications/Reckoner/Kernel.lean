module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Cashier

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac WindowOp
set_option autoImplicit false

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {K U V : FB C} {i : Mor K U} {r : Mor U K} {δ : Mor U V}

private theorem strict_gen (split : i ≫ₐ r = aid _) (kernel : ((gen C).map i).range =
    ((gen C).map δ).ker) : Strict i r δ where
  split := split
  kernel := kernel
  window w := by
    have mono : i.StrictMono := by
      intro d
      apply Mor.Monic.of_seq (g := (win d).map r)
      rw [← AF.map_seq, split, AF.map_aid]
      exact (Mor.IsIso.aid _).monic
    rw [← kernel, genRed_range mono]
  universal f eq := by
    apply gen_faithful
    have h : (gen C).map f ≫ₐ (gen C).map δ = 0 := by rw [← AF.map_seq, eq, AF.map_zero]
    rw [AF.map_seq, AF.map_seq]
    apply Mor.ext
    intro x
    obtain ⟨y,e⟩ := (ExactA.iff_range.mpr kernel).exists_of_eq_zero (y := (gen C).map f x)
      (by rw [← Mor.seq_apply,h]; simp)
    rw [Mor.seq_apply,Mor.seq_apply, ← e, ← Mor.seq_apply, ← Mor.seq_apply,
      ← Mor.seq_assoc, ← AF.map_seq, split, AF.map_aid, Mor.aid_seq]

theorem Strict.zero (h : Strict i r δ) : i ≫ₐ δ = 0 := by
  apply gen_faithful
  rw [AF.map_seq, AF.map_zero]
  exact Mor.range_le_ker_iff.mp h.kernel.le

theorem strict_of_universal (split : i ≫ₐ r = aid _) (zero : i ≫ₐ δ = 0)
    (universal : ∀ {X} (f : Mor X U), f ≫ₐ δ = 0 → f ≫ₐ r ≫ₐ i = f) :
    Strict i r δ := by
  refine strict_gen split (le_antisymm (Mor.range_le_ker_iff.mpr ?_) ?_)
  · rw [← AF.map_seq,zero,AF.map_zero]
  obtain ⟨_,_,f,_,_,e⟩ := gen_lift_cut ((gen C).map δ).ker
  have z := Mor.range_le_ker_iff.mp e.le
  rw [← AF.map_seq, ← (gen C).map_zero _ _] at z

  rw [← e, ← universal _ (gen_faithful z), ← Mor.seq_assoc, AF.map_seq]
  exact Mor.range_seq_le ..

theorem Strict.transfer {K' U' V' : FB C} {i' : Mor K' U'} {r' : Mor U' K'} {δ' : Mor U' V'}
    (h : Strict i r δ) {a : Mor K K'} {b : Mor U U'} {c : Mor V V'}
    (hi : i ≫ₐ b = a ≫ₐ i') (hδ : δ ≫ₐ c = b ≫ₐ δ')
    (ha : a.IsIso) (hb : b.IsIso) (hc : c.IsIso)
    (split : i' ≫ₐ r' = aid _) : Strict i' r' δ' := by
  apply strict_gen split
  exact ((ExactA.iff_range.mpr h.kernel).transfer
    (by rw [← AF.map_seq, ← AF.map_seq, hi])
    (by rw [← AF.map_seq, ← AF.map_seq, hδ])
    ((gen C).map_isIso ha).epic ((gen C).map_isIso hb).epic ((gen C).map_isIso hc).monic).range

variable [LocalCore C] [SemTensor C] [TailTensor C]

/-- Strict with any formal-bundle spectator. -/
theorem Strict.wr (h : Strict i r δ) (X : FB C) : Strict (i ▷ₐ X) (r ▷ₐ X) (δ ▷ₐ X) := by
  apply strict_gen
  · rw [← wr_seq,h.split,tMap_aid]
  · erw [gen_tensor,gen_tensor,AF.map_aid]
    exact ((tRight_exact ((gen C) X)).map_exact (ExactA.iff_range.mpr h.kernel)).range

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
