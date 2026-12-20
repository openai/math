/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Coverage
public import OAI.NumberTheory.RankCircuits.Lens.Cover

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace HitSide
variable {n : HitSide} {L H : Slot} {S : HFinset hPrimes}

namespace Stencil
variable (st : n.Stencil L H S)
include st

open StencilCover in
private theorem bracket (F : ℝˢ → ℝˢ)
    (mono : ∀ x y, (n.wide L H).Cell x y → F x ≤ F y)
    (lF : IsInternal F)
    {l r : ℝˢ} (cell : (n.wide L H).Cell l r) :
    let v := hsumOn (n.inside L H S l r) fun p =>
      hitWeight p * (F (n.tile L H p).b - F (n.tile L H p).a)
    ∃ c d, l ≤ c ∧ c ≤ d ∧ d ≤ r ∧ c-l ≤ n.rim L H ∧ r-d ≤ n.rim L H ∧
      ((n.nar L H).ell - n.fog L H) * (F d - F c) ≤ v ∧
      v ≤ ((n.nar L H).ell + n.fog L H) * (F r - F l) := by
  let c := min r (l + n.rim L H)
  let d := max c (r - n.rim L H)
  have lr := cell.2.1
  have rim : 0 ≤ n.rim L H := by trop
  have lc : l ≤ c := by cash
  have cd : c ≤ d := by cash
  have dr : d ≤ r := by cash
  refine ⟨c,d,lc,cd,dr,by cash,by cash,?_⟩
  refine StencilCover.integrate (n.inside L H S l r)
    (fun p => (n.tile L H p).a) (fun p => (n.tile L H p).b) hitWeight F
    l c d r _ _ lc cd dr ?_ ?_ ?_ ?_ (lF:=lF)
  · intro p hp
    obtain ⟨_,a,b⟩ := mem_inside.mp hp
    exact ⟨a,(Slot.lt _).le,b,by trop⟩
  · exact fun x y lx xy yr => mono x y ⟨cell.1.trans lx,xy,yr.trans cell.2.2⟩
  · intro q cq qd
    exact (st.coverage cell q (cell.1.trans (lc.trans cq.le)) (qd.le.trans (dr.trans cell.2.2))).2
      (by cash) (by cash)
  · exact fun q lq qr => (st.coverage cell q (cell.1.trans lq.le) (qr.le.trans cell.2.2)).1

end Stencil

end HitSide

/-- Legal monotone primitive on slot, mass growth controlled on cells. -/
structure Slot.StencilMass (s : Slot) (F : ℝˢ → ℝˢ) (V E : ℝˢ) : Prop where
  rep : IsInternal F
  legalF : Legal F
  mono : ∀ x y, s.Cell x y → F x ≤ F y
  density : ∀ x y, s.Cell x y →
    F y - F x ≼ V * (s.muOn x y / s.mu + E)

theorem Slot.StencilMass.bound {s : Slot} {F} {V E x y : ℝˢ}
    (m : s.StencilMass F V E) (e : E ≺ 1) (cell : s.Cell x y) : F y - F x ≼ V := by
  trop [m.density _ _ cell]

namespace HitSide.Stencil
variable {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable (st : n.Stencil L H S)
variable {F : ℝˢ → ℝˢ} {V : ℝˢ}

private theorem rim_small
    (m : (n.wide L H).StencilMass F V (n.error L H))
    {x y : ℝˢ} (cell : (n.wide L H).Cell x y) (w : y-x ≤ n.rim L H) :
    F y - F x ≼ V * n.error L H := by
  trop [cell.mu_le,(n.wide L H).muOn_nonneg cell.2.1,m.density _ _ cell]


private theorem width_of_bracket {d e f v full core V : ℝˢ}
    (fog : f ≼ d*e) (hf : full ≼ V) (hc : core ≼ V)
    (gap : full-core ≼ V*e)
    (low : (d-f)*core ≤ v) (high : v ≤ (d+f)*full) :
    v-d*full ≼ V*d*e := by
  trop +ring [f*core, f*full, d*(full-core)]

include st

/-- Weighted stencil estimate against any stencil mass primitive. -/
theorem estimate (m : (n.wide L H).StencilMass F V (n.error L H))
    {l r} (cell : (n.wide L H).Cell l r) :
    (hsumOn (n.inside L H S l r) fun p =>
      hitWeight p * (F (n.tile L H p).b - F (n.tile L H p).a)) -
        (n.nar L H).ell * (F r - F l)
      ≼ V * (n.nar L H).ell * n.error L H := by
  obtain ⟨c,d,lc,cd,dr,w₁,w₂,low,high⟩ := st.bracket F m.mono m.rep cell
  have ac := cell.1.trans lc
  have db := dr.trans cell.2.2
  refine width_of_bracket (fog_bound n L H) (m.bound st.small cell)
    (m.bound st.small ⟨ac,cd,db⟩) ?_ low high
  trop only [rim_small m ⟨cell.1,lc,cd.trans db⟩ w₁,rim_small m ⟨ac.trans cd,dr,cell.2.2⟩ w₂]

end HitSide.Stencil
end OAI.NumberTheory.RankCircuits.Square
