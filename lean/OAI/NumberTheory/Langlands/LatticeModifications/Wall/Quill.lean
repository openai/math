module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RiserFiber

/-!
Canvas for annex
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
variable {G : Ground} {ι κ σ : Type}
  [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [G.Basis]

lemma canvas [Fintype σ] {X : Space G.k} {f : X ⟶ G.meadow σ} (h : OpenImm f) :
    Canvas (G.meadowOp _) (G.chartOp _ f) f :=
  ⟨h,rfl,(G.meadow_strong _).rep⟩

lemma canvas_pair [FlatBasic G.k] [Fintype σ] [Fintype ι] [Fintype κ]
    {X Y : Space G.k} {x : AbsOp X} {y : AbsOp Y} {f : X ⟶ G.meadow ι} {g : Y ⟶ G.meadow κ}
    {h : X ×ₛ Y ⟶ G.meadow σ} (e : ι ⊕ κ ≃ σ)
    (s : Canvas (G.meadowOp _) x f) (t : Canvas (G.meadowOp _) y g)
    (a : ∀ {A : G.Alg} (z : (X ×ₛ Y).obj A) i,
      h.app z (e i) = Sum.elim (f.app z.1) (g.app z.2) i) :
    Canvas (G.meadowOp _) (boxOp (prod.isPullback ..) x y) h := by
  rw [G.meadow_split (u:=e ∘ Sum.inl) (v:=e ∘ Sum.inr)
    (by convert e.bijective using 1; ext (_|_) <;> rfl)]
  exact s.box t _ _ (Space.hom_ext fun _ z => funext fun i => (a z (.inl i)).symm)
    (Space.hom_ext fun _ z => funext fun i => (a z (.inr i)).symm)

end Ground

namespace Shape
open Ground
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable {m l : ℕ} [NeZero l]

def plumeOp (g : m ≤ l) := R.chartOp _ (S.plume g)

variable [R.Basis] [FlatBasic R.k]
variable (g : m ≤ l)

lemma perch_canvas [NeZero m] :
    Canvas (S.loftOp l) (boxOp (prod.isPullback ..) (R.dialOp m) (S.plumeOp g)) (S.perch g) :=
  (canvas loft_open.2).continue (canvas_pair (S.ventilate g) (R.dial_canvas m)
    (canvas (S.plume_open g)) (fun _ _ => S.waft_apply g _ _ _))

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [R.Basis] [FlatBasic R.k] in
lemma pins_apply {A : R.Alg} (z : S.Platform l A) (i) :
    (S.pins l).app z (fullEquiv i) = Sum.elim z.1 z.2.1 i := by
  change Sum.elim _ _ (fullEquiv.symm _) = _
  rw [Equiv.symm_apply_apply]; rfl

lemma annex_canvas [NeZero m] :
    Canvas (S.platformOp l) (boxOp (prod.isPullback ..) (S.skyOp m) (S.plumeOp g)) (annex g) := by
  refine (canvas pins_open).continue (canvas_pair ((Equiv.sumAssoc ..).trans
    ((Equiv.sumCongr (.refl _) (S.ventilate g)).trans fullEquiv)) (S.blue_canvas m)
    (canvas (S.plume_open g)) ?_)
  rintro A z i
  rw [comp_app,Equiv.trans_apply,Equiv.trans_apply,pins_apply]
  rcases i with (i|i)|i
  · rfl
  · exact S.waft_apply g _ _ (.inl i)
  · exact S.waft_apply g _ _ (.inr i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
