module

public import OAI.NumberTheory.Langlands.LatticeModifications.CalibrateProof
public import OAI.NumberTheory.Langlands.AG.Classify
import OAI.NumberTheory.Langlands.LatticeModifications.OneEffective
import OAI.NumberTheory.Langlands.LatticeModifications.Effective
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints

/-! # Classifying lattices via smooth spaces -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space QC

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E] (l : ℕ∞)


lemma viaQ {A : CommAlgCat.{0} k} [PerfectRing A p] (x y : Spec A ⟶ latSpace p k n E)
    (f : ∀ i, (pull x).obj (Q p k n i) ≅ (pull y).obj (Q p k n i)) :
    ∃ g : Spec A ⟶ isoJet p k n E l, g ≫ src .. = x ∧ g ≫ tgt .. = y := by
  obtain ⟨a,h,-⟩ := exists_oneAct (x := x.app (𝟙 A)) (y := y.app (𝟙 A))
    (fun i => appEquiv (f i) (𝟙 A))
  obtain ⟨L,m,rfl⟩ := exists_pt zero_lt_one a
  obtain ⟨es,et⟩ := h
  change (src ..).app _ = _ at es
  change (tgt ..).app _ = _ at et
  rw [src_pt] at es
  rw [tgt_pt] at et
  exact ⟨ofPoint (pt l L m),
    by rw [ofPoint_comp,src_pt,es,ofPoint_app_id],
    by rw [ofPoint_comp,tgt_pt,et,ofPoint_app_id]⟩


variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [Good (Space.pt k)] [FlatAPI k] [GrassChowAPI k]

public lemma classifiable : Classifiable p k n E l := by
  intro Y _ i
  obtain ⟨A,B,_,_,f,u,N,α,d,hf,ha,hn,hn'⟩ := classify_test p _ (fun e =>
    (rankQ p k n e).pull i)
  obtain ⟨t,ht⟩ := realizeQ p k n E B N hn
  obtain ⟨a,es,et⟩ := viaQ p k n E l (f ≫ i) (u ≫ t) (fun e =>
    (hn' e).some.symm ≪≫ (pull u).mapIso (ht e).some)
  exact ⟨_,_,f,u,t,a,α,d,hf,ha,es,et⟩

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
