module

public import OAI.NumberTheory.Langlands.LatticeModifications.DropHomotopy
public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.LatticeModifications.EdgeJet
import OAI.NumberTheory.Langlands.AG.Classify
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.AG.TestBasis
import OAI.NumberTheory.Langlands.AG.Op.Strong.Inherit

/-! # Clutch homotopy proof -/


open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}
  [ChowBM k] [Biv (Space k)] [JetDigitIso p k n E] {l : ℕ}

private lemma trivializes (h : BHomotopy (teich p k n E l).toPt)
    {i o : X ⟶ latSpace p k n E} (P : isoBundle.Pen l i o)
    {j} {f : Y ⟶ X} (s : IsPullback j f (isoJet.ends p k n E l) (prod.lift i o)) :
    BHomotopy f := by
  have := JetDigitIso.isIso P
  have a : BHomotopy (P.chart ≫ isoBundle.base ..) := by
    rw [P.chart_base]
    exact h.base (prod.isPullback ..).flip
  have b := (BHomotopy.iso (inv P.chart)).comp a
  rw [IsIso.inv_hom_id_assoc] at b
  rw [← s.isoIsPullback_hom_snd _ _ (isoBundle.isPullback ..)]
  exact (BHomotopy.iso _).comp b

variable [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [Orientation k] [AffineHomotopyAPI k] [GradeLaw (Space k)]

variable (p k n E)

public lemma dropHomotopy (h : ∀ l, BHomotopy (teich p k n E l).toPt) :
    DropHomotopy p k n E where
  drop σ w l := by
    intro X Y i j e r s
    have st : ((returnLeg.orientDrop ..).base s).Strong _ :=
      ((JetOrientationLaws.strong l).base _).base s
    refine Op.Homotopy.bijective (d := -(jetDim n E l : ℤ)) ?_
    have a : TestBasis (fun T : Space k =>
        ∃ (R : CommAlgCat.{0} k) (_ : PerfectRing R p), T = Spec R) := by
      intro T _
      obtain ⟨R,g,f,b⟩ := spec_basis p T
      exact ⟨_,f,⟨R,g,rfl⟩,b⟩
    apply a.homotopy st.rep
    rintro T U u v f z ⟨R,_,rfl⟩
    apply (st.base z).homotopy
    let x := u ≫ i ≫ pb.fst _ _
    let b := toPt (Spec R) ≫ latSpace.stdHom p k n E
    have bx : x ≫ chain.src .. = b := by
      simp only [x,Category.assoc,pb.condition, r.w_assoc]
      exact Space.hom_ext fun _ _ => latSpace.F_std 1 σ
    obtain ⟨g,g₁,g₂⟩ := chain.exists_jet x l
    have y := z.paste_horiz (s.paste_horiz (returnLeg.isPullback_drop ..))
    rw [bx] at g₁
    have end_eq : u ≫ i ≫ returnLeg.lattices _ _ (𝟙 _) =
        prod.lift b (x ≫ chain.tgt ..) := by
      apply prod.hom_ext
      · simp [r.w]; rfl
      · simp [x]
    rw [end_eq] at y
    exact trivializes (h l) ⟨b ≫ isoJet.refl .., g, by simp, by simp [b], g₁, g₂⟩ y

end OAI.NumberTheory.Langlands.LatticeModifications
