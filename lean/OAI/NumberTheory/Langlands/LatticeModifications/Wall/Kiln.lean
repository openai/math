module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Winter
import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Heat: polarized factorization just on reduced caps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

namespace Mint.Node
variable {k : Type} [Field k] [ChartedAPI k]
  {M N : Node k} {X : Space k} {G : GD X} {f : M.space ⟶ X}

omit [ChartedAPI k] in
def Kiln (F : GD.Map M.gd G f) := (M.capIncl.trans F).Temple

lemma cap_cart (h : M.gd.Floor) : M.capIncl.Cart :=
  h.base.cart_red M.stable M.closed.isLocallyClosed

lemma Map.Strict.cap {a : M.Map N} (ha : a.Strict) (n : N.gd.Floor) :
    ∃ (v : M.closedCap.space ⟶ N.closedCap.space)
      (d : GD.Map (M.gd.restrict _) (N.gd.restrict _) v),
      v ≫ N.closedCap.ι = M.closedCap.ι ≫ a.f ∧
      d.arr ≫ N.capIncl.arr = M.capIncl.arr ≫ a.map.arr := by
  apply (cap_cart n).cover (n.chart.red_closed N.closed) (reduced_red ..)
    (M.capIncl.trans a.map)
  rintro _ ⟨x,rfl⟩
  unfold closedCap
  rw [range_red,ptMap_comp, ← mem_preimage,ha]
  exact (range_red _).subset ⟨x,rfl⟩

variable [GD.TempleAPI k]

lemma Kiln.pre {F : GD.Map M.gd G f} (h : Kiln F) (m : M.gd.Floor)
    {a : N.Map M} (ha : a.Strict) :
    Kiln (a.map.trans F) := by
  obtain ⟨_,d,e,t⟩ := ha.cap m
  unfold Kiln at h ⊢
  apply (h.pre d).congr
  · rw [← Category.assoc,e,Category.assoc]
  · simp only [GD.Map.trans, ← Category.assoc,t]

variable [AmpleAPI] [GD.TileAPI k]

lemma Kiln.without (n : N.gd.Floor) {a : M.Map N} (ha : a.Strict)
    (g : G.Floor) {p : N.space ⟶ X} (hp : FiniteMap (N.closedCap.ι ≫ p))
    {F : GD.Map N.gd G p} (hc : F.Cart)
    (h : Kiln (a.map.trans F)) :
    Kiln a.map := by
  obtain ⟨_,d,e,t⟩ := ha.cap n
  have ch := n.chart.red N.closed.isLocallyClosed
  have dc := cap_cart n
  have u : d.Temple := by
    apply (g.temple_finite (dc.trans hc) ch hp).mp
    unfold Kiln at h
    apply h.congr
    · rw [← Category.assoc, ← Category.assoc,e]
    · simp only [GD.Map.trans, ← Category.assoc,t]
  exact (u.post_affine n dc ch (n.chart.red_closed N.closed).affine).congr e t

end Mint.Node

variable {R : Roster} {S : Shape R}
  {a : ℕ} {q q' : Eon} [ReelBase R]

namespace Eon.Valid

variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q')
  (i : R.I) (α : Type) [Finite α]

def Baked (e : q ≤ q') (i : R.I) (α : Type) [Finite α] : Prop :=
  Node.Kiln ((h.step h' e i α).map.trans (h.beacon i α))

variable [WrapAPI R.k] [CourtyardAPI R.k] [ChartedAPI R.k]
  [GD.TempleAPI R.k] [AmpleAPI] [GD.TileAPI R.k] [ScanAPI R] [LandAPI S]

lemma kiln (b : S.Bright q.l) (c : h.Baked h' e i α) :
    Node.Kiln (h.step h' e i α).map :=
  Node.Kiln.without (h.floor b i α) (h.step_strict ..) b.floor
    ((palette.shell (ReelBase.branch h i) (h.ppAct i) α).finite_red
      (h.floor b i α).chart (h.node i α).closed)
    (h.beacon_cart i α) c

omit [WrapAPI R.k] in
lemma kiln_twist (b : S.Bright q'.l) (c : h.Baked h' e i α)
    {m : ℕ} {Z : Lug S m} (z : Z.Adornment)
    (k : m ≤ (h.reed i α).level) (k' : m ≤ q'.l) :
    Node.Kiln ((Z.step h h' e i k k' α).map.trans (Z.crestMap k)) := by
  have f := Node.Kiln.pre c (h'.floor b i α) (Z.view_strict h' i k' α)
  obtain ⟨L,ha⟩ := z.ample
  apply GD.Map.Temple.projective (hy := (z.rise_pqp k).charted) (hz := (S.atlas_pqp q.l).charted)
    (hc := (Z.rise k).equivariant.reed_cart) (L := L.pull (Z.rise_equivariant k).map)
    (ha := ha.base (Z.rise_pullback k)) (hp := z.proper.universallyClosed.base (Z.rise_pullback k))
  unfold Node.Kiln at f
  apply f.congr rfl
  ext A x
  refine Reframe.Arrow.ext rfl ?_
  have p := (h.down h' e i α).eqv.le
  change Shape.Actor.lower le_rfl (Shape.Actor.lower p (Shape.Actor.lower le_rfl x.val.actor)) =
    Shape.Actor.lower le_rfl (Shape.Actor.lower le_rfl (Shape.Actor.lower p x.val.actor))
  simp only [Shape.Actor.lower_refl]

end Eon.Valid

open Filter

class Oven (R : Roster) [ReelBase R] : Prop where
  baked [Subsingleton R.I] {S : Shape R} {a l : ℕ}
      (b : S.Bright l) (i : R.I) (α : Type) [Finite α] (x : Years S a l) :
    ∀ᶠ y in atTop, ∃ e : x ≤ y, x.2.1.Baked y.2.1 e i α

variable [WrapAPI R.k] [CourtyardAPI R.k] [ChartedAPI R.k]
  [GD.TempleAPI R.k] [AmpleAPI] [GD.TileAPI R.k] [ScanAPI R] [Oven R]

lemma templeReel [∀ S : Shape R, LandAPI S] : TempleReel R where
  step i _ b α _ x := by
    filter_upwards [Oven.baked b i α x] with y hy
    obtain ⟨e,h⟩ := hy
    exact ⟨e,x.2.1.kiln _ _ _ _ (b.mono x.2.2) h⟩

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Node.FireAPI R.k R.p]
  [LandAPI S] [Subsingleton R.I] {l : ℕ}

omit [GD.TempleAPI R.k] in
lemma Shape.Bright.warm [Gr.StageAPI R.k] (b : S.Bright l) (i : R.I) (α : Type) [Finite α] :
    (S.reel i a l α).Warm := by
  intro x
  filter_upwards [Oven.baked b i α x] with y hy
  obtain ⟨e,h⟩ := hy
  exact ⟨e,Node.FireAPI.heat (x.2.1.ice (b.mono x.2.2) i α)
    (y.2.1.ice (b.mono y.2.2) i α) h⟩

lemma Lug.Adornment.warm {m : ℕ} {Z : Lug S m} (z : Z.Adornment)
    (b : S.Bright l) (k : m ≤ l) (i : R.I) (α : Type) [Finite α] :
    (Z.reel i a k α).Warm := by
  intro x
  filter_upwards [Oven.baked b i α x] with y hy
  obtain ⟨e,h⟩ := hy
  exact ⟨e,Node.FireAPI.heat (x.2.1.twist_ice (b.mono x.2.2) i α z (k.trans x.2.2))
    (y.2.1.twist_ice (b.mono y.2.2) i α z (k.trans y.2.2))
    (x.2.1.kiln_twist _ _ _ _ (b.mono y.2.2) h z _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
