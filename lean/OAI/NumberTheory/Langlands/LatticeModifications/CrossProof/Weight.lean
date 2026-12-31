module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitResidue
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # A split downward gap is a weight line -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  {A : CommAlgCat.{0} k} [PerfectRing A p]

open Fix Step

local notation "T" => torus p k n E

variable [Grass.API]

section

variable {k} {X : Space k} [Zariski X] [PerfectLocal p X] {M N L : QC X}

private lemma compare {f : M ⟶ N} {g : M ⟶ L}
    (hn : N.HasRank 1) (hl : L.HasRank 1) (hf : QC.Surjective f) (hg : QC.Surjective g)
    (eq : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (a : X A) v,
      f.app a v = 0 ↔ g.app a v = 0) :
    Nonempty (N ≅ L) := by
  have : Zariski (Grass M 1) := (Grass.representable_π ..).relZariski.dom
  let x := Grass.lift (𝟙 X) M hn _ hf
  let y := Grass.lift (𝟙 X) M hl _ hg
  have e : x = y := by
    apply PerfectLocal.hom_ext p
    intro A _ a
    exact congrArg (fun q => (⟨a, q⟩ : Grass M 1 A))
      (QuotientPoint.ext (Submodule.ext (eq A a)))
  exact ⟨(Grass.liftIso (𝟙 X) M hn _ hf).symm ≪≫
    eqToIso (congrArg (fun z => (QC.pull z).obj (Grass.Q ..)) e) ≪≫
    Grass.liftIso (𝟙 X) M hl _ hg⟩

end

variable {p k}
  {D D' : E → Fin n → ℤ} {e : E} {i : Fin n}
  (jump : ∀ j, D' e j = D e j + if j = i then 1 else 0)
include jump

omit [Grass.API] in
private lemma hit (L : Lines p n E A)
    (H : Lat p n A) (he : H.pt = (splitMap p k D).app (Lats.pt L) e)
    (v : H.sub) :
    v.val ∈ (split D' L e).sub ↔
      (weightProj p k D e i).app (Lats.pt L) (lat.residue he v) = 0 := by
  have a : H = split D L e := Lat.pt_bijective.injective
    (he.trans (splitMap_eq D e rfl).symm)
  subst H
  have b : (split D L e).modify (Lat.redPoint _ _ (Finset.card_singleton i)) =
      split D' L e := by
    apply Lat.modify_diag
    intro j
    by_cases q : j = i <;> simp [twistLines, jump, q, ← shrinkBy_add, add_comm]
  erw [← b, Lat.mem_modify, ← lat.redEquiv_red]
  exact (weightProj_kernel D e (L := L) rfl _ _ _).trans (by simp)

open GhostSystem.Lat

lemma sheet_weight {H W : T ⟶ lat p k n}
    (h : Ribbon true 1 H W) (a : H = splitMap p k D ≫ pi.π _ e)
    (b : W = splitMap p k D' ≫ pi.π _ e) :
    Nonempty (h.sheet.obj ≅ weightLine p k e i) := by
  subst H W
  let H := splitMap p k D ≫ pi.π _ e
  refine compare p h.rank (weightLine_rank ..)
    ((lat.family H).surjective_π _ h.down.le)
    (g := (lat.reductionIso H).hom ≫ weightProj p k D e i) ?_ ?_
  · refine (QC.Surjective.of_isIso _).comp ?_
    intro A a v
    obtain ⟨w, r⟩ := (weightProj_bijective D e a).surjective (Pi.single i v)
    exact ⟨w, (congrFun r i).trans (Pi.single_eq_same ..)⟩
  intro A _ x m
  obtain ⟨L, rfl⟩ := Lats.pt_bijective.surjective x
  obtain ⟨v, rfl⟩ := (lat.family H).residue_surj _ m
  erw [π_residue, h.down.proj_eq_zero, QC.comp_app, lat.reductionIso_residue]
  refine Iff.trans ?_ (hit jump L _ (lat.pt_lattice _) v)
  have c : lat.lattice ((splitMap p k D').app (Lats.pt L) e) = split D' L e :=
    Lat.pt_bijective.injective ((lat.pt_lattice _).trans (splitMap_eq D' e rfl).symm)
  rw [← c]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
