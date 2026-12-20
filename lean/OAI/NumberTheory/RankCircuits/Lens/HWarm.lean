/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.HSlice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open RateGrid
open scoped Tally

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {s : Slot}

namespace RadialView
variable {X Y : C.Obj}

namespace On
variable {P : RadialView X} {Q : RadialView Y} {U V : X.Sub}

theorem hl_mono_at (p : P.On s.a s.b) (hs : s.Warm g G) (h : U ⊆ₐ[g] V) :
    (P.hl s U).val ≤ₐ[g.v] (P.hl s V).val := by
  rtrop [p.hl_leak hs.inRange U V, h.tiny]

theorem hl_congr_at (p : P.On s.a s.b) (hs : s.Warm g G) (h : U ≡ₐ[g] V) :
    (P.hl s U).val =ₐ[g.v] (P.hl s V).val := by
  trop [p.hl_mono_at hs h.1,p.hl_mono_at hs h.2]

theorem eq_of_hl_at (p : P.On s.a s.b) (hs : s.Warm g G) (h : U ⊆ₐ[g] V)
    (e : (P.hl s V).val ≤ₐ[g.v] (P.hl s U).val) : U ≡ₐ[g] V := by
  apply h.eq_of_approx_dim
  have e₁ := p.hl_slope_lower hs.inRange (show U ⊓ V ≤ V from inf_le_right)
  have e₂ := p.hl_slope_upper hs.inRange (show U ⊓ V ≤ U from inf_le_left)
  have := h.tiny
  unfold Obj.Sub.leak at this
  rtrop [s.b_le]

theorem hl_slice_at (p : P.On s.a s.b) (hs : s.Warm g G)
    {x y : ℝˢ} (c : s.Cell x y) (hu : U ≤ (P.slice x y).range) (m : g.Mod U.dim.val) :
    y⁻¹ * U.dim.val ≤ₐ[g.v] (P.hl' s U).val ∧
    (P.hl s U).val ≤ₐ[g.v] x⁻¹ * U.dim.val := by
  obtain ⟨h,j⟩ := p.hl_slice hs.inRange c hu
  rtrop +ring [((G.res y⁻¹).val - y⁻¹) * U.dim.val, ((G.res x⁻¹).val - x⁻¹) * U.dim.val]

theorem hl_mod (p : P.On s.a s.b) (hs : s.Warm g G) (m : g.Mod U.dim.val) :
    g.Mod (P.hl s U).val := by
  rtrop [p.hl_nonneg U,p.hl_le hs.inRange U]

theorem hl'_mod (p : P.On s.a s.b) (hs : s.Warm g G) (m : g.Mod U.dim.val) :
    g.Mod (P.hl' s U).val := by
  rtrop [p.hl'_nonneg U,p.hl'_le U,p.hl_mod hs m]

theorem hl_cut_iff (p : P.On s.a s.b) (hs : s.Warm g G) {f : X ⟶ₕ X} (h : f.Projector)
    (comm : ∀ t, (P t).comp f = f.comp (P t)) (U : X.Sub) :
    f.image U ⊆ₐ[g] U ↔ (P.hl s (f.image U)).val +
      (P.hl s ((Hom.id X - f).image U)).val =ₐ[g.v] (P.hl s U).val := by
  rw [Obj.Sub.leAt_eye]
  rtrop [p.hl_gain hs.inRange h comm U, (f.image U).leak_nonneg U,s.b_le]

end On

namespace Split
variable {P : RadialView X} {Q : RadialView Y} {U V : X.Sub}

theorem hl'_eq (u : P.Split g U) (p : P.On s.a s.b) (hs : s.Warm g G) :
    (P.hl' s U).val =ₐ[g.v] (P.hl s U).val := by
  have lp : Legal P := p.legal
  obtain ⟨i₀,hx⟩ := (show Legal (fun i : RateGrid.Index G =>
    ((P (s.fcut (l i))).image U).leak U) by legal).exists_max
  let x := s.fcut (l i₀)
  have e : P.hl s U - P.hl' s U ≤ s.hrate G * (((P x).image U).leak U) := by
    unfold hl hl'
    focus_sum
    intro i
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
    refine le_trans ?_ (hx i)
    rw [Obj.Sub.leak, inf_comm _ U, (p.proj _).inf_image]
  rtrop [p.hl'_le U,(u x).tiny]

theorem hl_modular (u : P.Split g U) (v : P.Split g V) (p : P.On s.a s.b) (hs : s.Warm g G) :
    (P.hl s (U ⊓ V)).val + (P.hl s (U ⊔ V)).val =ₐ[g.v]
      (P.hl s U).val + (P.hl s V).val := by
  rtrop [p.hl_submod U V,p.hl'_supermod U V,u.hl'_eq p hs,v.hl'_eq p hs,
    p.hl'_le (U ⊓ V),p.hl'_le (U ⊔ V)]

theorem hl_slice_add (u : P.Split g U) (p : P.On s.a s.b) (hs : s.Warm g G)
    {x m y : ℝˢ} (xm : x ≤ m) (my : m ≤ y) :
    (P.hl s ((P.slice x m).image U)).val + (P.hl s ((P.slice m y).image U)).val =ₐ[g.v]
      (P.hl s ((P.slice x y).image U)).val := by
  rw [← p.split_left xm my,← p.split_right xm my,Hom.image_comp,Hom.image_comp]
  exact (p.hl_cut_iff hs (p.proj _) (fun _ => p.comm _ _) _).mp ((u.slice p _ _) m)

end Split
end RadialView
end OAI.NumberTheory.RankCircuits.Square
