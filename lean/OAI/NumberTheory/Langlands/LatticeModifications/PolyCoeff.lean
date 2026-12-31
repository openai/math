module

import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
public import OAI.NumberTheory.Langlands.AG.PolyLines
public import OAI.NumberTheory.Langlands.AG.Op.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.OneEffective
import OAI.NumberTheory.Langlands.LatticeModifications.Effective
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints

/-! # Polynomial coefficients for tuples of rank-one lattices -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space QC

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E] (l : ℕ∞)


lemma viaResidue {A : CommAlgCat.{0} k} [PerfectRing A p] (x y : Spec A ⟶ latSpace p k n E)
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


variable [BM (Space k)] [Biv (Space k)]

lemma src_tgt_pull [JetAcyclic p k n E] (l : ℕ) (hl : 0 < l) (b : A (latSpace p k n E)) :
    A.pull (src p k n E l) b = A.pull (tgt ..) b := by
  have hs : Function.Bijective (A.pull (src p k n E l)) :=
    (JetAcyclic.acyclic hl).src.bijective (.id _) (.id_vert _)
  obtain ⟨c,e⟩ := hs.2 (A.pull (tgt ..) b)
  have g := congrArg (A.pull (refl ..)) e
  rw [← A.pull_comp, ← A.pull_comp, refl_src,refl_tgt,A.pull_id,A.pull_id] at g
  subst c
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space QC isoJet

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (E : Type) [Finite E]

def characters : E → Line (latSpace p k 1 E) :=
  fun i => ⟨_,(lat.hasRank_red ..).pull (pi.π _ i)⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]

abbrev coeffPoly : MvPolynomial E ℚ →ₐ[ℚ] A (latSpace p k 1 E) :=
  MvPolynomial.aeval (fun i => c1 (characters p k E i))

variable [ChernAPI k] [AffineHomotopyAPI k]
  [Good (Space.pt k)] [BMLaws (Space k)] [CycleAPI k] [ChowPointAPI k] [ProjChowAPI k]

omit [Finite E] in
lemma coeff_inj : Function.Injective (coeffPoly p k E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q h
  apply poly_zero_of_lines (k := k)
  intro X _ L
  obtain ⟨S,_,s,hs⟩ := spec_basis p X
  obtain ⟨y,hy⟩ := realizeQ p k 1 E S _ (fun i => ((L i).pull s).isLine)
  have hi : Function.Bijective (A.pull s) :=
    hs.bijective (.id _) (.id_vert _)
  apply hi.1
  rw [pull_line_poly L s _ (fun i => rfl), ← pull_line_poly (characters p k E) y (fun i => (L i).pull s)
    (fun i => c1_iso (hy i).some.symm), ← coeffPoly, h,map_zero,map_zero]

variable [FlatAPI k] [JetAcyclic p k 1 E]

lemma test_poly {Y : Space k} [Good Y] (t : Y ⟶ latSpace p k 1 E)
    (x : A (latSpace p k 1 E)) :
    ∃ q, A.pull t (coeffPoly p k E q) = A.pull t x := by
  obtain ⟨R,T,_,_,f,g,M,hf,he,hg⟩ := classify_poly p (fun i => (characters p k E i).pull t)
  obtain ⟨y,hy⟩ := realizeQ p k 1 E T _ (fun i => (M i).isLine)
  obtain ⟨q,eq⟩ := hg (A.pull y x)
  have e : A.pull y (coeffPoly p k E q) = A.pull y x :=
    (pull_line_poly (characters p k E) y M (fun i => c1_iso (hy i).some.symm) q).trans eq
  obtain ⟨a,es,et⟩ := viaResidue p k 1 E (1:ℕ) (f ≫ t) (g ≫ y)
    (fun i => (he i).some ≪≫ (pull g).mapIso (hy i).some)
  have hi : Function.Bijective (A.pull f) := hf.bijective (.id _) (.id_vert _)
  have h b : A.pull f (A.pull t b) = A.pull g (A.pull y b) := by
    rw [← A.pull_comp, ← A.pull_comp, ← es, ← et,A.pull_comp,A.pull_comp,
      src_tgt_pull p k _ _ _ zero_lt_one]
  exact ⟨q,hi.1 (by rw [h,h,e])⟩


variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [Panorama p k 1 E] [Framing p k 1 E]

lemma coeffEnvelope : Op.Envelope (fun i => c1 (characters p k E i)) where
  one _ := c1_degree _
  injective := coeff_inj p k E
  span {i x} hx := by
    obtain ⟨D,-,hi⟩ := Panorama.rich (p := p) (k := k) (n := 1) (E := E) 1 zero_lt_one (i+1)
    obtain ⟨t,ht⟩ := Panorama.lift D
    obtain ⟨_,-⟩ := Panorama.duality D
    have hs := Panorama.bij (Panorama.view D hi ht) Framing.unit (i := i)
      (by omega) (.id_vert t)
    obtain ⟨q,eq⟩ := test_poly p k E t x
    obtain ⟨r,-,er⟩ := Op.poly_part (fun j => c1_degree (characters p k E j)) q i
    refine ⟨r, er.symm.trans (hs.2.1 (Op.mem_piece_singleton.mpr
      (Op.part_degree _ (.id _) i)) (Op.mem_piece_singleton.mpr hx) ?_)⟩
    rw [A.pull_apply,A.pull_apply] at eq
    change Op.base ((coeffPoly p k E q).part i) _ = Op.base x _
    rw [Op.part_base _ (.id _), eq, ← Op.part_base _ (.id _), hx.part_self (.id _)]

end OAI.NumberTheory.Langlands.LatticeModifications
