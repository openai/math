module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dome.Detect
public import OAI.NumberTheory.Langlands.AG.ChowDescent
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.LatticeModifications.Battery
import OAI.NumberTheory.Langlands.LatticeModifications.Sap
import OAI.NumberTheory.Langlands.LatticeModifications.EdgeJet
import OAI.NumberTheory.Langlands.AG.Classify
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Detection after adjoining returning frames -/


open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

open isoJet

variable {R : CommAlgCat.{0} k} [PerfectRing R p]

private lemma primer {l : ℕ∞} (hl : 0 < l) (x : uAtlas p k σ w l R) :
    ∃ c : isoJet p k n E (1 : ℕ) R, Wired σ c ∧ (src ..).app c = x.base := by
  let a := (lower (show ↑(1 : ℕ) ≤ l from Order.add_one_le_of_lt hl)).app x.clutch
  have ha : (gd p k n E (1 : ℕ)).Edge a x.base x.path.tgt :=
    ⟨(src_lower_app ..).trans x.start, (tgt_lower_app ..).trans x.finish⟩
  obtain ⟨j,hj⟩ := chain.exists_edge x.path (1 : ℕ)
  have h := ha.comp hj.inv
  exact ⟨_, h.tgt.trans (x.src.trans (congrArg (latSpace.F p k n 1 σ).app h.src.symm)), h.src⟩

private lemma lamp {l : ℕ∞} (hl : 0 < l) (x : Spec R ⟶ uAtlas p k σ w l) :
    ∃ q : Spec R ⟶ sap p k n σ 0 (1 : ℕ), q ≫ sap.cell .. = x ≫ returnLeg.base .. := by
  obtain ⟨c, h, e⟩ := primer hl (x.app (𝟙 R))
  refine ⟨ofPoint ⟨(c, _), ⟨Within.refl .., canCarry_src c, (carry_src _).trans h⟩⟩, ext_spec ?_⟩
  erw [Space.comp_app,ofPoint_id]; exact e

private lemma promote {x y : latSpace p k n E R} {j}
    (h : (gd p k n E (1 : ℕ)).Edge j x y) (m : ℕ∞) :
    ∃ j, (gd p k n E m).Edge j x y := by
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,rfl⟩ := Lats.pt_bijective.surjective y
  obtain ⟨g,e,-⟩ := edge_exists_pt (L := L) (M := M) rfl rfl h (by simp)
  exact ⟨_,edge_pt rfl rfl e⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [AffineHomotopyAPI k]

private lemma test (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {α β : A X}
    (h : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (y : Spec R ⟶ X),
      A.pull y α = A.pull y β) : α = β := by
  apply A.ext
  intro T _ u x
  obtain ⟨S,_,f,hf⟩ := spec_basis p T
  have e : A.pull u α = A.pull u β :=
    (hf.bijective (.id _) (.id_vert f)).injective
      (show A.pull _ _ = A.pull _ _ from by rw [← A.pull_comp, ← A.pull_comp]; exact h ..)
  simpa [A.cap_pull] using congrArg (fun γ => A.cap (𝟙 T) γ x) e

variable [LangAPI k] [IntegralLang p n E] [DescentAPI k] [AffineEtaleAPI k]
  [ChowModelAPI k] [FlatBasic k]

variable (p k n E)

public lemma dome [TargetLocal (k := k) FiniteMap] : Dome p k n E where
  detect {σ w l} hl {X} f m {α β} h := by
    have ht : 0 < (↑(1 : ℕ) : ℕ∞) := by simp
    have r : (↑(1 : ℕ) : ℕ∞) + (0 : ℕ) + (0 : ℕ) ≤ (1 : ℕ) := by simp
    let g := oak.ooze p k n σ 0 (1 : ℕ) (1 : ℕ)
    obtain ⟨fg,eg⟩ := oak.ooze_geo p k n σ ht r
    have bg : BProper g := fg.proper.universallyClosed.bproper
      (fg.affine.bsmooth_etale eg).rep
    have sg := oak.ooze_surj p k n σ ht r
    apply test p
    intro R _ x
    obtain ⟨q,e⟩ := lamp hl (x ≫ f)
    have s := pb.isPullback g q
    have surj : Function.Surjective (ptMap (pb.snd g q)) := by
      rw [← Set.range_eq_univ, s.flip.range_ptMap, Set.range_eq_univ.mpr sg, Set.preimage_univ]
    refine op_injective_proper (bg.base s) surj (.id_vert _) ?_
    change A.pull _ _ = A.pull _ _
    apply test p
    intro S _ z
    rw [← A.pull_comp, ← A.pull_comp, ← A.pull_comp, ← A.pull_comp]
    let L := latSpace.std p n E S
    let a := (pb.fst g q).app (z.app (𝟙 S))
    let j := (oak.key ..).app a
    have hj : (gd p k n E (1 : ℕ)).Edge j L ((sap.cell ..).app (g.app a)) :=
      ⟨(oak.fits a).std,rfl⟩
    obtain ⟨u,hu⟩ := promote hj m
    refine h _ _ (ofPoint u) (ext_spec ?_) ?_
    · erw [Space.comp_app,ofPoint_id]; exact hu.src
    · simp only [Category.assoc] at e ⊢
      rw [← e, ← s.w_assoc]
      apply ext_spec
      erw [Space.comp_app,ofPoint_id]; exact hu.tgt

end OAI.NumberTheory.Langlands.LatticeModifications
