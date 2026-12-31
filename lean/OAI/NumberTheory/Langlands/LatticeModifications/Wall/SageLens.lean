module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Flow

/-!
# The layer lens

Push the deposit used in chamber charges to the special incidence,
after the change of frame and layer (`spTether`). This starts at any
(model used as bare Skiff, say any rig used with the chamber belt)
above a lit spooled model.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable {R : Roster}

namespace Shape.Rattle.Roll

variable {S : Shape R} {r : S.Rattle}
  {l l' m : ℕ} {k : S.Fits m l}

def bedMap : r.basin k ⟶ (Layer.plain S l).sp where
  app x := ⟨(R.origin.app (),x.val.2),rfl⟩
  naturality φ _ := Subtype.ext (Prod.ext (R.origin.naturality φ ()) rfl)

variable {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}

lemma Wake.bed (w : p.Wake e k k') :
    w.map ≫ bedMap = p.spool.special.map := by
  ext _ x
  exact Subtype.ext (Prod.ext (p.spool.special.map.app x).2.symm rfl)

variable [NeZero l]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E] [ChartChow R.k]

/-- Layer-change interpretation. `y` and `z` are top cycles on perfect-QP,
uniquely specified by the evaluations. -/
def Lens (w : p.Wake e k k') : Prop :=
  ∃ y : ECy p.spool.special.space (S.rawDim l),
  ∃ z : ECy (r.basin k) (S.rawDim l),
  ECy.eval (𝟙 _) y = p.spool.foam ∧
  (∀ [Good (S.atlas l)], ECy.eval (𝟙 _) z =
    r.token.act (pb.isPullback ..) ((S.atlasOp l).eval (ptClass _))) ∧
  ECy.push w.map y = z ∧
  ∀ {O : Layer S} {T : Trait S} (N : Model O T) (a : N.Map p.spool),
    a.layer.e = 1 → N.skiff.Valid →
    (∃ β, S.RiseOp a.layer.le β) ∧
    ∀ β, S.RiseOp a.layer.le β →
      a.Flow (Category.id_comp _) β y ∧ a.Flow w.bed β z

end Shape.Rattle.Roll

class LensAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [Good (pt R.k)] [Crossing R.p R.k R.n R.E] [ChartChow R.k] : Prop where
  lens {S : Shape R} {r : S.Rattle} {A : Ordnance S}
      {M : Model (Layer.plain S 1) A.T} {B : Ordnance r.dst}
      {l l' m : ℕ} [NeZero l] {p : r.Roll A M B l l'} {e : r.Hot → EStamp M.gd}
      {k : S.Fits m l} {k' : r.dst.Fits m l'} :
    p.Wave e k k' → p.Lit e → ∀ w : p.Wake e k k', Shape.Rattle.Roll.Lens w

alias Shape.Rattle.Roll.Wave.lens := LensAPI.lens

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
