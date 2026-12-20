/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.ViewLeak

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Pt
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.View g} (x : V.Pt) (y : W.Pt)
variable {f k : V.carrier ⟶ₕ W.carrier}

theorem leak_zero_of_obs (h : ∀ a : V.carrier.El V.obs, f a = 0) :
    x.leak f y = 0 := by
  have t : f.range ⊆[V.obs] ⊥ := by
    intro b e
    obtain ⟨a,rfl⟩ := Hom.mem_range.mp e
    simp [h]
  rw [HX.Obj.Sub.leAt_iff_vanish,HX.Obj.Sub.leak_bot, ← Hom.rank,
    Obs.Vanish,Chart.obs_unit, Chart.obs_q] at t
  obtain ⟨X,hx⟩ := x.lift_raw
  obtain ⟨Y,hy⟩ := y.lift_raw
  obtain ⟨b,_,m,Xb,Yb⟩ := hx.fits.both hy.fits
  have r := hx.leak f hy
  have l : V.unit ≤ (V.jointUnit W).unit := le_max_left ..
  have v := V.le
  rtrop [Xb.leak_le_rank f Yb (by trop) (by trop), x.leak_nonneg f y]

private theorem leak_le_obs (h : ∀ a : V.carrier.El V.obs, f a = k a) :
    x.leak f y ≤ x.leak k y := by
  have e : x.leak (f-k) y = 0 := leak_zero_of_obs _ _ fun a => by simp [h]
  simpa [e] using x.leak_add (f-k) y k
theorem leak_congr_obs (h : ∀ a : V.carrier.El V.obs, f a = k a) :
    x.leak f y = x.leak k y :=
  le_antisymm (leak_le_obs x y h) (leak_le_obs x y fun a => (h a).symm)

end OAI.NumberTheory.RankCircuits.Arena.Pt
