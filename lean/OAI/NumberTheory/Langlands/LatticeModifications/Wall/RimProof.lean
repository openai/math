module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Rim: designated limbs see the boundary and its complement
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space Mint

private lemma cartFF {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f : X ⟶ Y} {F : GD.Map G H f}
    (hc : F.Cart) (hf : ClosedImm f) : F.FF := by
  intro _ x y a e
  obtain ⟨b,r,s⟩ := hc.sq.exists_app a x e.src
  refine ⟨b,⟨⟨s,?_⟩,r⟩,fun c h => hc.sq.app_ext (h.2.trans r.symm) (h.1.src.trans s.symm)⟩
  refine (Space.mono_iff_injective f).mp hf.mono _ ?_
  rw [← F.tgt,r,e.tgt]

variable {R : Roster} {S : Shape R} [ReelBase R] {m : ℕ}

namespace Lug.Hom

variable {Z W : Lug S m} (f : Lug.Hom Z W)
  (i : R.I) (a : ℕ) {l : ℕ} (k : m ≤ l) (α : Type) [Finite α]
lemma limb_strict (x : Years S a l) :
    ptMap (f.twist (x.2.1.reed i α) (k.trans x.2.2)) ⁻¹' ((W.reel i a k α).obj x).cap =
      ((Z.reel i a k α).obj x).cap := by
  ext v
  change ptMap (W.twist (x.2.1.reed i α) (k.trans x.2.2)).map
      (ptMap (f.twist _ _) v) ∈ (x.2.1.node i α).cap ↔ _
  rw [← ptMap_comp,f.twist_map]
  rfl

private def limb (hc : ClosedImm f.f)
    (hr : ∀ x, Reduced ((Z.reel i a k α).obj x).space) :
    (W.reel i a k α).Limb where
  tower := Z.reel i a k α
  inc x := ⟨_, (f.twist_equivariant _ _).map,(f.limb_strict i a k α x).subset⟩
  strict := f.limb_strict i a k α
  reduced := hr
  closed _ := hc.base (f.twist_pullback _ _).flip
  ff _ := cartFF (f.twist_equivariant _ _).reed_cart (hc.base (f.twist_pullback _ _).flip)
  square {x y} h := by
    refine ⟨.ofEq rfl ?_⟩
    ext A b
    refine Reframe.Arrow.ext rfl ?_
    have p := (x.2.1.down y.2.1 h i α).eqv.le
    change Shape.Actor.lower p (Shape.Actor.lower le_rfl b.actor) =
      Shape.Actor.lower le_rfl (Shape.Actor.lower p b.actor)
    simp only [Shape.Actor.lower_refl]

end Lug.Hom

omit [ReelBase R] in
private lemma twist_rng {Z W : Lug S m} (f : Lug.Hom Z W)
    (r : Reed S) (k : m ≤ r.level) :
    range (ptMap (f.twist r k)) = ptMap (W.twistMap k) ⁻¹' range (ptMap f.f) := by
  ext y
  have sq := f.twist_pullback r k
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨ptMap (Z.twistMap k) x, by rw [← ptMap_comp, ← ptMap_comp,sq.w]⟩
  · rintro ⟨v,h⟩
    obtain ⟨x,d,-⟩ := sq.exists_pt y v h.symm
    exact ⟨x,d⟩

namespace Drape

variable {T : Trait S} {M : Model (Layer.plain S m) T} (D : Drape M)

omit [ReelBase R] in
private lemma rng_s :
    Set.range (ptMap D.s) = closure D.stamp.suppᶜ := by
  apply le_antisymm
  · have h : Dense (ptMap D.s ⁻¹' D.stamp.suppᶜ) := by
      have h := D.strict
      rw [EStamp.pull_supp] at h
      exact h
    rintro _ ⟨x,rfl⟩
    have g : MapsTo (ptMap D.s) (ptMap D.s ⁻¹' D.stamp.suppᶜ) D.stamp.suppᶜ := fun _ h => h
    exact (g.closure (continuous_ptMap D.s)) (h x)
  · apply closure_minimal _ D.s_closed.universallyClosed.isClosed_range
    intro y hy
    have h := D.cover
    rw [D.range] at h
    exact (show y ∈ _ from h.symm.subset trivial).resolve_right hy

variable (i : R.I) (a : ℕ) {l : ℕ} (k : m ≤ l) (α : Type) [Finite α]

private lemma seam_eq (x : Years S a l) :
    (D.seam x.2.1 i (k.trans x.2.2) α).supp =
      ptMap (M.lug.twistMap (r := x.2.1.reed i α) (k.trans x.2.2)) ⁻¹' D.stamp.supp :=
  EStamp.pull_supp ..

variable [WrapAPI R.k] [CourtyardAPI R.k] [ChartedAPI R.k] [BranchGeometryAPI R.k]

private lemma seam_S (x : Years S a l) :
    Set.range (ptMap (D.sHom.twist (x.2.1.reed i α) (k.trans x.2.2))) =
      closure (D.seam x.2.1 i (k.trans x.2.2) α).suppᶜ := by
  have v := (x.2.1.bead i α).geometry (S.atlas_pqp _)
  have o : UnivOpen ((x.2.1.reed i α).focus (k.trans x.2.2)) :=
    v.2.comp (S.broad_forget _)
  have e := ((o.base (M.lug.twist_pullback (k.trans x.2.2)).flip).isOpenMap
    ).preimage_closure_eq_closure_preimage (continuous_ptMap _) D.stamp.suppᶜ
  rw [twist_rng,show Set.range (ptMap D.sHom.f) = closure D.stamp.suppᶜ from D.rng_s,D.seam_eq i a k]
  exact e

end Drape

variable [WrapAPI R.k] [CourtyardAPI R.k] [ChartedAPI R.k] [BranchGeometryAPI R.k]
  [GD.TempleAPI R.k] [AmpleAPI] [GD.TileAPI R.k] [ScanAPI R] [Oven R]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Node.FireAPI R.k R.p]

lemma reelWarm [Gr.StageAPI R.k] [∀ S : Shape R, LandAPI S] : ReelWarm R where
  shape i _ _ h α _ := h.warm i α
  lug z i _ _ h e α _ := z.warm h e i α
  rim {_} {S m} {_} {M} D hc i a l b k α _ := by
    have red {Z : Lug S m} (z : Z.Adornment) (x : Years S a l) :
        Reduced ((Z.reel i a k α).obj x).space :=
      (x.2.1.twist_ice (b.mono x.2.2) i α z (k.trans x.2.2)).floor.chart.reduced
    refine ⟨?_,?_,⟨D.sHom.limb i a k α D.s_closed (red D.adornS), D.adornS.warm b k i α,
      D.seam_S i a k α⟩,D.qHom.limb i a k α D.q_closed (red D.adornQ),D.adornQ.warm b k i α,?_⟩
    · intro x
      exact ⟨M.lug.charted_twist hc (x.2.1.reed_valid i α).chart _,
        (LandAPI.fresh _).toAiry,LandAPI.flat _⟩
    · intro x y e
      rw [D.seam_eq i a k,D.seam_eq i a k]
      ext w
      simp only [mem_preimage, ← ptMap_comp]
      rfl
    · intro x
      rw [D.seam_eq i a k, ← show Set.range (ptMap D.qHom.f) = D.stamp.supp from D.range]
      exact twist_rng D.qHom _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
