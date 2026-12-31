module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze
public import OAI.NumberTheory.Langlands.AG.AbsBox

/-! Product formulas for absolute meadow orientations. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

open AG Space

variable (G : Ground)
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]

/-- Basic input about Chow theory on affine space and its perfection. -/
class Basis : Prop where
  ordinary (ι : Type) [Fintype ι] :
    BSmooth (toPt (G.unitFlat ι)) (Fintype.card ι)
  ordinary_space (ι : Type) [Fintype ι] :
    (flatOp (toPt (G.unitFlat ι))).Homotopy (-(Fintype.card ι : ℤ))
  core_equiv (ι : Type) [Fintype ι] : BEquiv (G.meadowFlat ι)
  core_space (ι : Type) [Fintype ι] : (core_equiv ι).op.Homotopy 0

variable [Basis G]

lemma meadowOp_eq (ι : Type) [Fintype ι] :
    G.meadowOp ι = (flatOp _).chain (Basis.core_equiv (G := G) ι).op := by
  rw [meadowOp,dite_eq_left (Basis.core_equiv (G := G) ι)]; rfl

lemma meadow_homotopy (ι : Type) [Fintype ι] :
    (G.meadowOp ι).Homotopy (-(Fintype.card ι : ℤ)) := by
  rw [meadowOp_eq]
  simpa only [Op.chain, add_zero] using (Basis.ordinary_space (G := G) ι).thenAs (Basis.core_space (G := G) ι)
    (show _ = toPt _ from Subsingleton.elim ..)

lemma meadow_strong (ι : Type) [Fintype ι] :
    (G.meadowOp ι).Strong (-(Fintype.card ι : ℤ)) :=
  (G.meadow_homotopy ι).toStrong

variable {ι κ σ : Type} {u : ι → σ} {v : κ → σ}

section
omit [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [G.Basis]

def pick (u : ι → σ) : G.unitFlat σ ⟶ G.unitFlat ι :=
  ⟨fun z => (z.1,z.2 ∘ u),fun _ _ => rfl⟩

lemma pickSquare (e : Function.Bijective (Sum.elim u v)) :
    Rect (G.pick u) (G.pick v) := by
  refine isPullback_of_app (Subsingleton.elim ..) ?_ ?_
  · intro A x y h1 h2
    refine Prod.ext rfl (funext fun k => ?_)
    obtain ⟨i|i,rfl⟩ := e.2 k
    · exact congrFun (congrArg Prod.snd h1) i
    · exact congrFun (congrArg Prod.snd h2) i
  · intro A x y _
    let E := Equiv.ofBijective _ e
    let w := Sum.elim x.2 y.2
    refine ⟨((),w ∘ E.symm),Prod.ext rfl ?_,Prod.ext rfl ?_⟩
    · exact funext fun i => congrArg w (E.symm_apply_apply (.inl i))
    · exact funext fun i => congrArg w (E.symm_apply_apply (.inr i))

lemma pick_meadow (u : ι → σ) :
    meadow.reindex u ≫ G.meadowFlat ι = G.meadowFlat σ ≫ G.pick u := by
  refine hom_ext fun _ x => ?_
  simp only [comp_app, meadowFlat_app]
  rfl

end

variable [FlatBasic G.k] [Fintype ι] [Fintype κ] [Fintype σ]

lemma meadow_split (e : Function.Bijective (Sum.elim u v)) :
    G.meadowOp σ = boxOp (G.meadowSquare e) (G.meadowOp ι) (G.meadowOp κ) := by
  have i := (Basis.ordinary (G := G) ι).flat
  have k := (Basis.ordinary (G := G) κ).flat
  rw [meadowOp_eq, meadowOp_eq, meadowOp_eq,
    boxOp_equiv (G.pickSquare e) _ _ _ i.rep k.rep _ _ (Basis.core_equiv σ)
      (G.pick_meadow u) (G.pick_meadow v)]
  congr 1
  unfold boxOp
  rw [flatOp_base k]
  exact (flatOp_thenAs i (k.base (G.pickSquare e).flip) _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
