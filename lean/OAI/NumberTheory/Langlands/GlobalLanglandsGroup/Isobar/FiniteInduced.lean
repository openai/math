module

public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.BZ.Classification

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar

open BZ

section Local

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma centered (a : Multiset (Irr K)) (h : ∀ x ∈ a, x.Tempered) :
    ∀ s ∈ a.bind Irr.blocks, s.exp = 0 := by
  intro s hs
  obtain ⟨x, hx, hs⟩ := Multiset.mem_bind.mp hs
  exact h x hx s hs

variable [Classification K]

/-- Upper normalized induction is irreducible with additive blocks on tempered inputs. -/
theorem blocks_induce_tempered (l : List (Irr K)) (h : ∀ x ∈ (l : Multiset (Irr K)), x.Tempered) :
    (induce l).Irred ∧
      (Irr.ofRep (induce l)).blocks = Multiset.bind l Irr.blocks := by
  induction l with
  | nil =>
    rw [Irr.blocks_eq_iff]
    exact Classification.induce_st (l := []) .zero
  | cons x l ih =>
    obtain ⟨hl, hb⟩ := ih fun _ hw => h _ (Multiset.mem_cons_of_mem hw)
    have eq : (Irr.ofRep x.rep).blocks + (Irr.ofRep (induce l)).blocks =
        Multiset.bind (x :: l) Irr.blocks := by
      rw [Irr.ofRep_rep, hb]
      exact (Multiset.cons_bind _ _ _).symm
    rw [← eq, induce_cons]
    apply Classification.prodAt_unlinked _ rfl x.irred hl
    rw [eq]
    exact .of_eq_exp 0 (centered _ h)

theorem local_induced [LocalReciprocityGL] (a : Multiset (Irr K)) (h : ∀ x ∈ a, x.Tempered) :
    ∃ π : Irr K, π.rank = (a.map Irr.rank).sum ∧ π.Tempered ∧
      π.blocks = a.bind Irr.blocks ∧
      localRec π = (a.map localRec).sum ∧
      ∀ l : List (Irr K), ↑l = a → (induce l).Irred ∧ Irr.ofRep (induce l) = π := by
  let π := Irr.ofBlocks (a.bind Irr.blocks)
  have key (l : List (Irr K)) (hl : ↑l = a) :
      (induce l).Irred ∧ Irr.ofRep (induce l) = π := by
    obtain ⟨hi, hb⟩ := blocks_induce_tempered l (hl.symm ▸ h)
    exact ⟨hi, (Irr.blocks_eq_iff _ _).mp (by rw [hb, hl])⟩
  refine ⟨π, ?_, (Irr.tempered_ofBlocks_iff _).mpr (centered a h),
    Irr.blocks_ofBlocks _, (LocalReciprocityGL.isRec K).blocks (Irr.blocks_ofBlocks _), key⟩
  obtain ⟨l, hl⟩ : ∃ l : List (Irr K), ↑l = a := ⟨a.toList, a.coe_toList⟩
  rw [← (key l hl).2, Irr.rank_ofRep, totalRank_eq_sum, ← hl]
  simp

end Local

variable {F : Type} [Field F] [NumberField F]

/-- Local parameter on an isobar at a finite place comes from a tempered irreducible
of the expected rank, given by the normalized induction in *any* order. -/
def FiniteInduced (I : Isobar F) (v : FinPlace F) : Prop :=
  ∃ π : Irr v.Comp, π.rank = I.rank ∧ π.Tempered ∧
    π.blocks = (I.map fun p => (p.cusp.loc v).toIrr).bind Irr.blocks ∧
    localRec π = I.params.finite v ∧
    ∀ l : List (TotalCusp F), ↑l = I →
      let R := induce (l.map fun p => (p.cusp.loc v).toIrr)
      R.Irred ∧ Irr.ofRep R = π

/-- Apply with `BZ.classification`, `Closure.finiteLLC`, `Closure.ramanujan F`. -/
theorem finiteInduced (cl : AllClassification) (loc : LocalReciprocityGL)
    (ram : Ramanujan F ⊤) (I : Isobar F) (v : FinPlace F) :
    FiniteInduced I v := by
  have := cl v.Comp
  let f (p : TotalCusp F) : Irr v.Comp := (p.cusp.loc v).toIrr
  have ht : ∀ x ∈ I.map f, x.Tempered := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (HilbDual.tempered_nonarch _).mp (ram _ le_top p.cusp v)
  obtain ⟨π, hr, ht, hb, hw, hi⟩ := local_induced _ ht
  rw [Multiset.map_map] at hr hw
  exact ⟨π, hr, ht, hb, hw, fun l hl => hi (l.map f) (by rw [← hl]; simp)⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar
