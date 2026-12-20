/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Clean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} (k : Setup z)

variable {x y : ℝˢ} {X Y : k.space.Sub}
variable {A : z.mat} {u : k.space.Aut}

theorem source_preimage (h : z.Pass x y A) (X) :
    (z.vx x y A).preimage (k.source y X) =
      k.source x ((z.ver k.B A).preimage X) := by
  unfold source
  rw [← Hom.preimage_comp,z.ev_vx k.live_B h,Hom.preimage_comp]

theorem source_one (wx : z.Width x) (wy : z.Width y) (le : x ≤ y) (X) :
    (z.vx x y 1).preimage (k.source y X) = k.source x X := by
  rw [k.source_preimage (wx.pass wy (by trop)),z.ver_one k.live_B]
  congr 1; ext; simp

/-- Flow along section arrows. -/
theorem source_leak (h : z.Pass x y A) (X Y) :
    ((z.vx x y A).image (k.source x X)).leak (k.source y Y) ≤
    ((z.ver k.B A).image X).leak Y := by
  rw [Hom.leak_image,k.source_preimage h,Hom.leak_image]
  exact (z.ev k.B x).leak_preimage_le ..

theorem source_scalar (fixed : k.Fixed X) {a : z.k.K}
    (h : z.Pass x y (z.scalar a)) (p : k.J.Mod (z.price (z.scalar a))) :
    (z.vx x y (z.scalar a)).image (k.source x X) ⊆ₐ[k.J] k.source y X := by
  rw [Sub.leAt_eye]
  xrtrop only [k.source_leak h X X,(fixed a p).tiny]

private theorem dim_source_pass (h : z.Pass x y A)
    (hx : x ≤ k.len) (hu : u.hom = z.ver k.B A) (X) :
    0 ≤ (k.source y (u.image X)).dim - (k.source x X).dim ∧
    (k.source y (u.image X)).dim - (k.source x X).dim ≤ z.G.res y - z.G.res x := by
  have e := k.source_preimage h (u.image X)
  rw [← hu,Iso.preimage_image] at e
  rw [← e, ← z.dim_V h.left, ← z.dim_V h.right]
  have i : ((z.ev k.B y).comp (z.vx x y A)).Injective := by
    rw [z.ev_vx k.live_B h,← hu]
    exact u.injective.comp (z.ev_inj k.live_B h.left (by change x ≤ₐ[_] k.len; trop))
  have j : (z.vx x y A).Injective := by
    intro _ a b eq
    exact i (by simp [eq])
  generalize z.vx x y A = f at *
  generalize k.source y _ = M
  rw [← j.dim_image (f.preimage M),Hom.image_preimage]
  have d : f.range.dim = (z.V x).dim := j.rank
  constructor <;> cash only [d, f.range.dim_inf_add_sup M, (f.range ⊔ M).dim_le,
    Sub.dim_mono (inf_le_right (a := f.range) (b := M))]

theorem debt_ver_ht (ha : z.ReadyVer k.f A) (hu : u.hom = z.ver k.B A) (X) :
    |k.debt (u.image X) - k.debt X| ≤ z.G.res (z.ht A) := by
  let x := k.W.v + z.ht A
  have wx : z.Width x := by trop +zetaDelta only [ha.bound]
  have e : z.G.res x = z.G.res k.W.v + z.G.res (z.ht A) :=
    Scale.res_add (by trop) (by trop only [ha.bound])
  have h := k.dim_source_pass (A := A)
    ⟨k.exp_width,wx,ha.ok,by trop +zetaDelta⟩ (by trop) hu X
  have q := k.dim_source_pass (k.exp_width.pass wx (by trop +zetaDelta))
    (u := 1) (by trop) (z.ver_one k.live_B).symm (u.image X)
  rw [Iso.image_one] at q
  unfold debt loss
  rw [Iso.dim_image]
  cash only [h,q,e]

theorem debt_ver (ha : k.f.Mod (z.price A)) (hu : u.hom = z.ver k.B A) (X) :
    |(k.debt (u.image X)).val - k.debt X| ≤ₐ[z.u.v] 2 * z.price A := by
  obtain ⟨D,N,d,n,b,f⟩ := z.clear_ver ha (by trop)
  obtain ⟨w,hw,e⟩ := f k.live_B
  rw [← hu] at e
  have q := k.debt_ver_ht (u := w*u) n e X
  rw [Iso.image_mul] at q
  xrtrop only [d.bound,n.bound,b,q,k.debt_ver_ht d hw (u.image X)]

variable {C : ℝˢ}

theorem regular_ver_iff (ha : k.J.Mod (z.price A))
    (hu : u.hom = z.ver k.B A) (X) :
    k.Regular C (u.image X) ↔ k.Regular C X := by
  have fixed := k.fixed_ver_iff ha hu X
  have e (Y) : (u.image X).delta (u.image Y) = X.delta Y :=
    u.injective.delta_image ..
  constructor
  · intro h
    refine ⟨fixed.mp h.fixed, h.nonneg, h.small, fun Y => ?_⟩
    have p := h.bound (u.image Y)
    rw [e] at p
    xtrop only [p, k.d_global_ver ha hu X,k.d_global_ver ha hu Y]
  · intro h
    refine ⟨fixed.mpr h.fixed, h.nonneg, h.small, fun Y => ?_⟩
    rw [← u.image_inv_image Y, e]
    xtrop only [h.bound (u⁻¹.image Y), k.d_global_ver ha hu X,
      k.d_global_ver ha hu (u⁻¹.image Y)]

theorem clean_ver_iff (ha : k.f.Mod (z.price A))
    (hu : u.hom = z.ver k.B A) (X) :
    k.Clean C (u.image X) ↔ k.Clean C X := by
  have r := k.regular_ver_iff (C := C) (by trop) hu X
  have d := k.debt_ver ha hu X
  exact ⟨fun h => ⟨r.mp h.toRegular,by xtrop only [ha,d,h.mod_debt]⟩,
    fun h => ⟨r.mpr h.toRegular,by xtrop only [ha,d,h.mod_debt]⟩⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup
