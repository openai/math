module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.LoftLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.AG.Cancel
import OAI.NumberTheory.Langlands.AG.Vent.VentBridge

/-! # Chain replacement -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w v : List (Step n E)} {a t l : ℕ}

section

open returnLeg

variable (w v) (f : latSpace p k n E ⟶ latSpace p k n E)

private lemma lattice_cart :
    IsPullback (pb.fst ..) (lattices w f (𝟙 _)) (chain.ends ..)
      (prod.map f (𝟙 _)) :=
  .of_bot (by rw [lattices_fst,Category.comp_id]; exact pb.isPullback ..)
    (by apply prod.hom_ext <;> simp [chain.ends,pb.condition] <;> rfl)
    (show IsPullback (prod.map f (𝟙 _)) prod.fst prod.fst f from
      .of_right (prod.isPullback ..).flip rfl (prod.isPullback ..).flip)

variable [BM (Space k)] [Biv (Space k)] [PairProper p k n E]

private lemma left_proper {X : Space k} {x y}
    (s : IsPullback (P := X) x y (lattices w f (𝟙 _)) (lattices v f (𝟙 _))) :
    BProper x := by
  have z := s.flip.paste_horiz (lattice_cart v f)
  rw [← (lattice_cart w f).w] at z
  obtain ⟨_,t,-⟩ := split_pb z.flip (pair.isPullback ..)
  exact (pair.fst_proper ..).base t.flip

end

variable [Finite E] {x : pt k ⟶ marked p k σ w} {y : pt k ⟶ marked p k σ v}
  (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
  (s : MarkRange v a t l) (hy : marked.MapsBounded y a)
  (e : finish x = finish y)
include r hx s hy e

private lemma sibling :
    ∃ i : over t l x ≅ over t l y,
      i.hom ≫ clasp .. = clasp .. ∧ i.hom ≫ tagKey .. = tagKey .. := by
  have m := stalk_pb s hy
  have g : bounded.lift hy ≫ bounded.last .. = bounded.lift hx ≫ bounded.last .. :=
    Space.hom_ext fun _ z => Subtype.ext (congrArg (·.app z) e.symm)
  rw [g] at m
  exact ⟨_, congrArg (· ≫ oak.clutch ..) ((stalk_pb r hx).isoIsPullback_hom_fst _ _ m),
    congrArg (· ≫ oak.key ..) ((stalk_pb r hx).isoIsPullback_hom_fst _ _ m)⟩

variable [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)]
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]
  [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E] [MarkerProper p k n E]
  [JetHomotopy p k n E] [LoftLaw p k n E]
  [DropHomotopy p k n E] [PairProper p k n E]

lemma amount_replace : amount t l x = amount t l y := by
  obtain ⟨i,c,k₀⟩ := sibling r hx s hy e
  have b := congrArg (· ≫ isoJet.src ..) c
  simp [clasp] at b
  have S : IsPullback i.hom (portal t l x) (portal ..) (𝟙 _) := by
    refine .of_horiz_isIso ⟨?_⟩
    rw [Category.comp_id]
    exact prod.hom_ext (Subsingleton.elim ..) b
  have g := orient_base r hx s hy (MarkerOrientationLaws.calibrated s hy).rep
    (𝟙 _) ((Category.id_comp _).trans e.symm) i.hom c k₀ S
  have T : IsPullback i.hom (project t l x ≫ returnLeg.base ..)
      (project t l y ≫ returnLeg.base ..) (𝟙 _) :=
    .of_horiz_isIso ⟨b.trans (Category.comp_id _).symm⟩
  have u : (returnSeed t l y).base T = returnSeed t l x := by
    erw [returnSeed,returnSeed,← g,Op.base_base,Op.base_base]
    rfl
  have iy : (i.hom ≫ project t l y) ≫ returnLeg.base .. = _ := (Category.assoc ..).trans b
  have d : (returnSeed t l x).post _ iy = deposit t l y := by
    have R : IsPullback i.hom (i.hom ≫ project t l y) (project ..) (𝟙 _) :=
      .of_horiz_isIso ⟨(Category.comp_id _).symm⟩
    rw [← u,← Op.post_base _ (homecoming s hy) vent.top (e := rfl) (.id_horiz _) R iy T,
      Op.base_id]
    rfl
  unfold amount
  rw [← d]
  let f := latSpace.F p k n 1 σ
  have P := pb.isPullback (returnLeg.lattices w f (𝟙 _)) (returnLeg.lattices v f (𝟙 _))
  refine Vent.bridge (returnLeg.isPullback_drop ..) (returnLeg.isPullback_drop ..)
    vent vent (congrArg (· ≫ prod.fst) P.w) (left_proper _ _ _ P) (left_proper _ _ _ P.flip)
    (homecoming r hx) ?_ rfl iy _
  exact c.symm

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
