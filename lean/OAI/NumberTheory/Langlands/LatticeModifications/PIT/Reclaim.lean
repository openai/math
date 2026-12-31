module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! # Receipt reissue for literally agreeing paint -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D : Type} {M : Machine I} {R : M.Revision}
  {s : Station I} {ℓ : Lamps M} {P : Plate ℓ} {Q : Plate (M := M.revise R) ℓ}

lemma Plate.claim_congr_root {p : Batch M.N} (r : Receipts M p)
    {P₁ P₂ : Plate ℓ} {i : I}
    (h : ∀ j, P₁.cut i (r i j).root = P₂.cut i (r i j).root) :
    P₁.claim r i = P₂.claim r i := by
  simp only [Plate.claim, Plate.packet, Plate.atom, Plate.signed, h]


lemma Clear.reissue {p : Sheet M.N D} (c : Clear s p) (cov : s.TwinCover M R)
    (eq : ∀ᶠ i in s.U.f, ∀ A ⊆ (s.K i).tokens, A.Fits s.F → A.Plain →
      HEq (P.cut i A) (Q.cut i A))
    {r : Receipts M p.box} (v : Receipts.Valid s.U r)
    {q : Batch M.N} (e : p.box = q) :
    ∃ r' : Receipts (M.revise R) q, Receipts.Valid s.U r' ∧
      ∀ᶠ i in s.U.f, HEq (Q.claim r' i) (P.claim r i) := by
  subst q
  obtain ⟨valid,rel⟩ := v.revise R (by
    filter_upwards [cov,c.holds] with i b j
    exact ⟨_,⟨b⟩,j⟩)
  refine ⟨_,valid,?_⟩
  filter_upwards [rel,eq,v,c.allowed.fits,c.allowed.valid,cov] with i h eq v f a b
  refine (h ℓ Q).symm.trans (heq_of_eq (Plate.claim_congr_root _ ?_))
  intro j
  have g := (v j).principal
  have w := g.subset.trans (p.box.subset_use _ _)
  have q := eq _ (w.trans a) (f.mono w) g.plain
  exact eq_of_heq ((Reprint.cut ⟨b⟩ Q (w.trans a)).trans q.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
