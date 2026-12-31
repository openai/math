module

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Series
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.GD.FreshHull
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Successive cuts with a controlled frontier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space GD

namespace Hasse
open _root_.CategoryTheory Set
variable {k : Type} [Field k] {X Y : Space k} {G : GD X}
  {s : Pixel G} {r : ℕ} {e : ℤ} {L : EPicR s.gd}

/-- Outside the next cut, generizations stay inside the protected pixel. -/
def Shield (b t u : Pixel G) : Prop :=
  ∀ x y : t.space.Pt, y ⤳ x → ptMap t.inc x ∉ u.set →
    ptMap t.inc x ∈ b.set → ptMap t.inc y ∈ b.set

private lemma pred_dim {a : ℕ∞} {n : ℤ} (h : (a:WithBot ℕ∞) < dimBound n) :
    (a:WithBot ℕ∞) ≤ dimBound (n-1) := by
  suffices hn : 0 < n by
    obtain ⟨m,e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n-1 by omega)
    rw [e, dimBound_natCast]
    rw [show n = (↑(m+1:ℕ):ℤ) by omega, dimBound_natCast] at h
    exact_mod_cast (show a ≤ ↑m from ENat.lt_natCast_add_one_iff.mp (by exact_mod_cast h))
  by_contra! hn
  have := h.trans_le (dimBound_mono hn)
  rw [dimBound_zero] at this
  exact this.not_ge (by exact_mod_cast (bot_le : (0:ℕ∞) ≤ a))

variable [ChartDimAPI k]

private lemma drop (hy : Charted Y)
    {f : X ⟶ Y} (hf : ClosedImm f)
    {W : Set Y.Pt} (hw : IsOpen W) (den : Dense W) (avoid : ∀ x, ptMap f x ∉ W)
    {d} (h : DimLE Y d) : DimLE X (d-1) := by
  have dr : DenseRange (ptMap (Y.red W).ι) := by
    rwa [DenseRange,range_red]
  apply dim_le_iff.mpr
  intro x
  rw [← dimCl_of_closedEmbedding hf.pt x]
  apply pred_dim
  apply lt_of_le_of_ne (dim_le_iff.mp h _)
  intro eq
  apply avoid x
  rw [← range_red W]
  exact (hy.red hw.isLocallyClosed).hits_dense hy dr h eq

lemma inc_closed (hx : Charted X) (s : Pixel G) : ClosedImm s.inc :=
  hx.red_closed s.closed

lemma stage (hx : Charted X) (s : Pixel G) : Charted s.space :=
  hx.red s.closed.isLocallyClosed

lemma narrow_closed (hx : Charted X) {t} (h : t ≤ s) :
    ClosedImm (Pixel.narrow h) := by
  have := (inc_closed hx s).mono
  exact ClosedImm.of_comp (g := s.inc) (inc_closed hx _) (Separated.of_mono _)

private lemma cart (hb : G.TileBase) (s : Pixel G) :
    s.map.Cart :=
  hb.cart_red s.stable s.closed.isLocallyClosed

private lemma down_cart (hb : G.TileBase) {t} (h : t ≤ s) :
    (Pixel.down h).Cart := .of_trans (D := s.map) (cart hb t) (cart hb s)

private lemma protect [TileAPI k] (hx : Charted X) (hg : G.Airy)
    {v} (tile : G.Tile v) {B : Set X.Pt} (bc : IsClosed B) (bs : G.Stable B) :
    ∃ W, v.Shade W ∧ Dense W ∧
      ∀ x ∈ W, x ∈ B → ∀ y, y ⤳ x → y ∈ B := by
  have op := (hg.arr hx).2
  let U := Bᶜ ∪ (closure Bᶜ)ᶜ
  have su : G.Stable U := bs.compl.union (bs.compl.closure op).compl
  obtain ⟨W,sh,sub,sup⟩ := tile.cover (hg.tileBase hx) su
    (bc.isOpen_compl.union isClosed_closure.isOpen_compl)
  rw [sh.stable.hull_eq op] at sup
  refine ⟨W,sh,?_,?_⟩
  · intro x
    by_cases h : x ∈ closure Bᶜ
    · exact closure_minimal (subset_trans subset_union_left sup) isClosed_closure h
    · exact sup (Or.inr h)
  · intro x hw hb y e
    have h := (sub hw).resolve_left (not_not.mpr hb)
    by_contra k
    exact h (e.mem_closed isClosed_closure (subset_closure k))

lemma protected_series [TileAPI k]
    (hx : Charted X) (hg : G.Airy) (b : Pixel G)
    (start : DimLE s.space (e+r))
    (floor : ∀ t : Pixel G, DimLE t.space (e-1) → t = ⊥)
    (tiled : s.gd.Tiled) (pos : L ∈ s.gd.positive)
    (rat : RealCoeff.Rational L) :
    ∃ H : Hasse s r, H.Proper e ∧ H.line = L ∧
      ∀ i, Shield b (H.step i) (H.step (i+1)) := by
  refine iterate _ start floor rat ?_
  have hb := hg.tileBase hx
  have tile := tiled.tile (hb.pull _ (cart hb s) (stage hx s)) rat pos
  intro t le
  have tv := tile.closed _ (down_cart hb le) (narrow_closed hx le)
  have hin := (inc_closed hx t).pt
  obtain ⟨W,sh,den,law⟩ := protect (stage hx t) (hg.cart _ (cart hb t)) tv
    (b.closed.preimage hin.continuous) (b.stable.preimage t.map)
  let u : Pixel G :=
    ⟨ptMap t.inc '' Wᶜ, hin.isClosedMap _ sh.isOpen.isClosed_compl,
      (cart hb t).image sh.stable.compl⟩
  have sub : u ≤ t := Pixel.le_iff.mpr (by
    rintro _ ⟨x,-,rfl⟩
    exact t.mem x)
  have pre : ptMap t.inc ⁻¹' u.set = Wᶜ :=
    preimage_image_eq _ hin.injective
  refine ⟨u,sub,?_,?_,?_⟩
  · rwa [pre,compl_compl]
  · intro d
    refine drop (stage hx t) (narrow_closed hx sub) sh.isOpen den (fun x => ?_)
    change _ ∈ Wᶜ
    rw [← pre,mem_preimage,← ptMap_comp]
    exact u.mem x
  · intro x y e h xb
    refine law x ?_ xb y e
    by_contra k
    exact h ⟨x,k,rfl⟩

end Hasse
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
