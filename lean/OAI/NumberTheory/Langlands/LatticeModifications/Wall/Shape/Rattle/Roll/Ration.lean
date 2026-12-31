module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI

/-!
# Incidence degrees on crossing
-/

@[expose] public noncomputable section

open CategoryTheory hiding pi
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll

open AG Space GD

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {l l' m : ℕ} {k : S.Fits m l}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}
  (w : p.Wake e k k')

variable {O : Layer S} {T : Trait S} {N : Model O T}



def Wake.ears := GD.tupleLift (fun z => (w.play z).actor)

def Wake.tab : p.spool.special.gd.Map (r.rod k).gd w.map :=
  (r.rod k).tab _ w.ears p.spool.special.baseMap
    rfl rfl (pi.hom_ext fun _ => (w.play _).fst)
    (pi.hom_ext fun _ => (w.play _).fst_arr)

lemma Wake.eye : w.map ≫ (r.rod k).eye = pi.lift (fun z => (w.play z).map) :=
  (r.edge m).hom_ext (by rw [Category.assoc, Rod.eye_top]; rfl)
    (by rw [Category.assoc, Rod.eye_side]; exact pi.hom_ext fun _ => (w.play _).fst.symm)

lemma Wake.eye_arr : w.tab.arr ≫ (r.rod k).eyeMap.arr = w.ears.arr := rfl

def Wake.traceMap (a : N.Map p.spool) :=
  a.special.gdMap.trans w.tab


variable [NeZero l] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E]

/-- Calibration of actual pressure intersection through the incidence
cycle in the basin. `CY` is explicitly characterized by the operation
`token` (full specialization correspondence). This is for **any**
equivariant line list on the basin; in particular it can mix left
and right chamber polarizations. And can keep any subcycle via top
clipping. -/
def Ration : Prop :=
  PerfectQP (S.atlas l) ∧ PerfectQP (r.basin k) ∧ DimLE (r.basin k) (S.rawDim l) ∧
  Cup.Stage (S.gd l) (r.rod k).gd (pb.snd ..) ∧ Cup.port (r.rod k).gd = ⊤ ∧
  ∃ CY : ECy (r.basin k) (S.rawDim l),
  (∀ [Good (S.atlas l)], ECy.eval (𝟙 _) CY =
    r.token.act (pb.isPullback ..) ((S.atlasOp l).eval (ptClass _))) ∧
  ∀ {O : Layer S} {T : Trait S} {N : Model O T} (a : N.Map p.spool),
  a.layer.e = 1 → N.skiff.Valid →
  ∀ {D : Setting R} (read : Reading D O) {ν}, D.Balanced ν →
  ∀ ls : List (r.rod k).gd.lineR, ls.length = S.dim →
  ∀ (s : Set (r.basin k).Pt) (t : Set N.special.space.Pt),
    (∀ x, HasDim x (O.fdim S.dim) → HasDim (ptMap (a.special.map ≫ w.map) x) (S.rawDim l) →
      (ptMap (a.special.map ≫ w.map) x ∈ s ↔ x ∈ t)) →
    (read.rate ν).cup.app N.special.gd N.special.map
        (ls.map (linePull (w.traceMap a))) (ECy.clip t N.surge) =
      ν 1 * (S.rawDegree l).cup.app (r.rod k).gd (pb.snd ..) ls (ECy.clip s CY)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
