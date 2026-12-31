module

public import OAI.NumberTheory.Langlands.AG.Canvas

public import OAI.NumberTheory.Langlands.AG.Op.RightFactor

import OAI.NumberTheory.Langlands.AG.BEquiv.EquivComp

/-!
The relative post calibration of meadow charts.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
variable (G : Ground) {ι : Type} [Fintype ι]
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [FlatBasic G.k] [G.Basis]

lemma meadow_post :
    (G.meadowOp ι).post (G.meadowFlat ι) (show _ ≫ toPt _ = _ from rfl) = flatOp _ := by
  rw [meadowOp_eq]
  exact Op.thenEquiv_post (Basis.ordinary (G:=G) ι).rep (Basis.core_equiv ι) _ _

variable {X Y : Space G.k}

section
omit [Fintype ι] [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [FlatBasic G.k] [G.Basis]
variable (p : Y ⟶ X) (a : Y ⟶ G.meadow ι)

def oval : Y ⟶ AffSpace X ι where
  app y := (p.app y, ((G.meadowFlat ι).app (a.app y)).2)
  naturality f y := by rw [p.naturality,a.naturality,Hom.naturality]; rfl

variable {p a}
lemma oval_pb (r : Rect a p) :
    IsPullback a (G.oval p a) (G.meadowFlat ι) (AffSpace.map (toPt X) ι) := by
  exact IsPullback.of_bot r (by ext; rfl) (AffSpace.isPullback (toPt X) ι)

lemma meadow_pe : PerfectEquiv G.p (G.meadowFlat ι) :=
  (PerfectEquiv.of_isIso _ (G.meadowPerf ι)).comp (PerfectEquiv.proj _ _)

lemma oval_pe (r : Rect a p) : PerfectEquiv G.p (G.oval p a) :=
  G.meadow_pe.base (G.oval_pb r)
end


lemma eq_oval {p : Y ⟶ X} {a : Y ⟶ G.meadow ι} (r : Rect a p) (α : Op p)
    (e : α.post (G.oval p a) (show _ ≫ AffSpace.π X ι = p from rfl) = flatOp _) :
    α = (G.meadowOp ι).base r := by
  let f : G.unitFlat ι ⟶ _ := toPt _
  have hf : BSmooth f (Fintype.card ι) := Basis.ordinary ι
  have s : IsPullback (AffSpace.map (toPt X) ι) (AffSpace.π X ι) f (toPt X) :=
    AffSpace.isPullback ..
  apply (Op.post_bijective (hf.rep.base s) ((Basis.core_equiv ι).base (G.oval_pb r))
    (show _ = p from rfl)).1
  dsimp only
  rw [e, ← Op.post_base (G.meadowOp ι) (e:=(show _ ≫ f = toPt _ from rfl)) (Basis.core_equiv ι).proper hf.rep s (G.oval_pb r),
    G.meadow_post, flatOp_base hf.flat s]

lemma meadow_rename {κ : Type} [Fintype κ] (h : ι → κ) (e : Function.Bijective h) :
    Canvas (G.meadowOp ι) (G.meadowOp κ) (meadow.reindex h) := by
  let g := Equiv.ofBijective h e
  let : IsIso (meadow.reindex (G:=G) h) :=
    inferInstanceAs (IsIso (meadow.reindexIso (G:=G) g).inv)
  let : IsIso (G.pick h) := by
    refine ⟨G.pick g.symm,?_,?_⟩
    · ext A x; exact Prod.ext rfl (funext fun i => congrArg x.2 (g.apply_symm_apply i))
    · ext A x; exact Prod.ext rfl (funext fun i => congrArg x.2 (g.symm_apply_apply i))
  refine ⟨.of_isIso _,?_,(G.meadow_strong _).rep⟩
  have m := Basis.ordinary (G:=G) ι
  have p := BEquiv.iso (G.pick h)
  have a := Basis.core_equiv (G:=G) ι
  have b := Basis.core_equiv (G:=G) κ
  have lo : (flatOp (toPt _)).chain p.op = flatOp (toPt _) := by
    rw [← flatOp_iso]
    exact flatOp_thenAs m.flat (OpenImm.of_isIso _).bsmooth.flat _
  rw [meadowOp_eq,meadowOp_eq, ← lo,flatOp_iso (meadow.reindex h),
    Op.chain_assoc _ _ _ m.rep a.proper.rep (.iso _) (G.pick_meadow h),
    Op.chain_assoc _ _ _ m.rep p.proper.rep b.proper.rep rfl]
  rw [BEquiv.then_equiv _ _ (b.comp p),BEquiv.then_equiv _ _ (b.comp p)]

lemma meadow_empty [IsEmpty ι] :
    Canvas (show AbsOp (pt G.k) from Op.unit _) (G.meadowOp ι) (toPt _) := by
  have : IsIso (toPt (G.meadow ι)) := (Space.isIso_iff_bijective _).mpr fun A =>
    ⟨fun _ _ _ => funext fun i => isEmptyElim i, fun _ => ⟨fun _ => 0,rfl⟩⟩
  have : IsIso (toPt (G.unitFlat ι)) := (Space.isIso_iff_bijective _).mpr fun A =>
    ⟨fun _ _ _ => Prod.ext rfl (funext fun i => isEmptyElim i), fun _ => ⟨((),0),rfl⟩⟩
  refine ⟨.of_isIso _,?_,BRep.id _⟩
  rw [flatOp_iso, meadowOp_eq, flatOp_iso]
  exact (BEquiv.then_equiv (BEquiv.iso (𝟙 (pt G.k))) _ (BEquiv.iso (toPt _)) _).trans
    (BEquiv.then_equiv _ _ _ _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
