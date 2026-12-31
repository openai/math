module

public import OAI.NumberTheory.Langlands.LatticeModifications.OrdinaryScript
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Ideal
public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace
public import OAI.NumberTheory.Langlands.WireOp
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.CylMul
import OAI.NumberTheory.Langlands.WireSys.Estimates
import Mathlib.Tactic.Ring

/-!
# Dyeing an ordinary record
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac


variable {K : Ac.{0}} [Tensor K] (b : Book K Sigil) (S : WireSys K)
  {W : Sigils} {x : ∀ A : Sigils, S.pred (b.v A)} (hx : Ordinary.On b S W x)
  (r : Book K.op Sigil) (hb : ∀ w, b.Strong w) (hr : ∀ w, r.Strong w)

def dyed (x : ∀ A : Sigils, S.pred (b.v A)) (A) :
    S.op.pred ((b.v A).op ⊗ₒ r.v A) :=
  S.op.ten.cyl (r.v A) (S.toOp _ (x A))

include hx in
theorem dyed_empty : dyed b S r x ∅ = ⊥ := by
  rw [dyed, hx.empty, S.toOp_top, S.op.ten.cyl_bot]

variable {A B C : Sigils}

include hx hb in
theorem dyed_mul (i : CatWords A B C) (j : C ⊆ W) :
    S.op.map ((b.op.tensor r).mul A B C) (S.op.ten.cyl _ (dyed b S r x A)) ≤
      dyed b S r x C := by
  apply whisker_mul
  rw [(hb W).op_mul i j]
  -- By duality this is the span bound.
  change x C ≤ S.pre ((hb W).mul_iso i j).iso.inv (S.ten.cyl _ (x A))
  have hs := hx.span hb i.left j
  rw [b.spanCut_eq S i] at hs
  rw [← S.map_hom]
  exact hs


theorem corank_dyed (A : Sigils) :
    corank (dyed b S r x A) = rk (x A) * S.op.mass (r.v A) := by
  unfold corank
  rw [dyed, S.op.rk_cyl, S.rk_toOp]
  rw [S.op.mass_tensor, S.mass_op]
  ring

include hx hb hr in
theorem dyed_sep [S.Independent] (i : CatWords A B C) (j : C ⊆ W)
    (sep : Disjoint A.forget.slots B.forget.slots) :
    corank (dyed b S r x C) = corank (dyed b S r x A) * corank (dyed b S r x B) := by
  rw [corank_dyed, corank_dyed, corank_dyed, hx.rk_assemble hb i sep j,
    ← S.op.mass_iso ((hr W).mul_iso i j).iso, S.op.mass_tensor]
  ring

theorem cat_withZoom {a d e : Badges} (i : CatWords a d e) (z) :
    CatWords (Badges.withZoom a z) (d.withZoom z) (e.withZoom z) := by
  constructor
  · rw [Finset.disjoint_left]
    rintro ⟨t,n⟩ ha hd
    exact Finset.disjoint_left.mp i.disj
      (Badges.mem_withZoom.mp ha).1 (Badges.mem_withZoom.mp hd).1
  · rw [← Badges.union_withZoom, i.eq]


include hb hr in
theorem pageLaw_dyed [S.Independent] (Z : Badges) (z : Dust.Zoom)
    (h : Ordinary.On b S (Z.withZoom z) x) :
    PageLaw ((b.op.tensor r).zoom z) S.op Z (fun a => dyed b S r x (Badges.withZoom a z)) where
  empty := by
    have e : ∀ a : Sigils, a = ∅ → dyed b S r x a = ⊥ := by
      rintro _ rfl
      exact dyed_empty b S h r
    exact e _ (Badges.empty_withZoom z)
  mul i j :=
    dyed_mul b S h r hb (cat_withZoom i z) (Badges.withZoom_mono j)
  sep i j d :=
    dyed_sep b S h r hb hr (cat_withZoom i z) (Badges.withZoom_mono j) (by simpa)

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
