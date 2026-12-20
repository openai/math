/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Mass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open RateGrid
open scoped Tally

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {s : Slot}

namespace RadialView
variable {X Y : C.Obj}

/-- Vertical (dimension) mass on a radial interval. -/
abbrev dimMass (P : RadialView X) (U : X.Sub) : CellMass G :=
  fun x y => ((P.slice x y).image U).dim

/-- Horizontal mass on a radial interval. -/
abbrev hlMass (P : RadialView X) (s : Slot) (U : X.Sub) : CellMass G :=
  fun x y => P.hl s ((P.slice x y).image U)

variable {P : RadialView X} {U : X.Sub}

namespace On

theorem slice_image_all (p : P.On s.a s.b) (U : X.Sub) : (P.slice s.a s.b).image U = U := by
  rw [p.slice_all]
  ext; simp [hx_mem]

theorem dimMass_full (p : P.On s.a s.b) (U : X.Sub) :
    P.dimMass U s.a s.b = U.dim := by rw [dimMass,p.slice_image_all]

theorem hlMass_full (p : P.On s.a s.b) (U : X.Sub) :
    P.hlMass s U s.a s.b = P.hl s U := by rw [hlMass,p.slice_image_all]

variable {x y : ℝˢ}

private theorem slice_mod (P : RadialView X) (m : g.Mod U.dim.val) (x y : ℝˢ) :
    g.Mod ((P.slice x y).image U).dim.val := by
  rtrop [(P.slice x y).dim_image_le U, ((P.slice x y).image U).dim_nonneg]

theorem hlMass_upper (p : P.On s.a s.b) (hs : s.Warm g G) (m : g.Mod U.dim.val) :
    (P.hlMass s U).Upper s g where
  legal := by have lp : Legal P := p.legal; legal
  nonneg := fun _ => p.hl_nonneg _
  mod := fun _ => p.hl_mod hs (slice_mod _ m _ _)
  subadd := by
    intro x y z c d
    unfold hlMass
    rtrop [p.hl_slice_le_add U c.2.1 d.2.1]

theorem scale_iff {a b x : ℝˢ} {g : Scale}
    (h : 0 < x) (m : g.Mod x) (n : g.Mod x⁻¹) :
    (x⁻¹*a ≤ₐ[g.v] b ↔ a ≤ₐ[g.v] x*b) ∧
    (b ≤ₐ[g.v] x⁻¹*a ↔ x*b ≤ₐ[g.v] a) := by
  have e : x*(b-x⁻¹*a) = x*b - a := by cash
  trop

theorem hlMass_ratio (p : P.On s.a s.b) (hs : s.Warm g G) (m : g.Mod U.dim.val) (c : s.Cell x y) :
    x * (P.hlMass s U x y).val ≤ₐ[g.v] (P.dimMass U x y).val ∧
      (P.dimMass U x y).val ≤ₐ[g.v] y * (P.hlMass s U x y).val := by
  have := s.b_le
  rw [← (scale_iff (by trop) (by trop) (by trop)).1,
    ← (scale_iff (by trop) (by trop) (by trop)).2]
  unfold hlMass dimMass
  rtrop [p.hl_slice_at hs c (Hom.image_le_range _ U) (slice_mod _ m _ _),
    p.hl'_le ((P.slice x y).image U)]

end On

theorem Split.dual (u : P.Split g U) (p : P.On s.a s.b) (hs : s.Warm g G)
    (m : g.Mod U.dim.val) :
    CellMass.Dual s g (P.dimMass U) (P.hlMass s U) where
  mu := {
    legal := by have lp : Legal P := p.legal; legal
    nonneg := fun _ => Obj.Sub.dim_nonneg _
    mod := fun _ => On.slice_mod _ m _ _
    add := fun c d => u.dim_slice_add p c.2.1 d.2.1
  }
  nu := { p.hlMass_upper hs m with add := fun c d => u.hl_slice_add p hs c.2.1 d.2.1 }
  lo := fun c => (p.hlMass_ratio hs m c).1
  hi := fun c => (p.hlMass_ratio hs m c).2

private theorem same_k {f : ℝˢ → ℝˢ → ℝˢ} (mf : ∀ x y, G.Mod (f x y))
    (gG : g ≤ G) (ν : CellMass G) (k : G.R) :
    CellMass.Same s g ν (fun x y => k * G.res (f x y)) ↔
      ∀ {x y}, s.Cell x y → (ν x y).val =ₐ[g.v] k.val * f x y := by
  unfold CellMass.Same
  apply forall₃_congr
  intro x y c
  rtrop +ring [mf x y,k.val*((G.res (f x y)).val - f x y)]

/-- Proportionality transfer from vertical to horizontal and back. -/
theorem Split.proportional (u : P.Split g U) (p : P.On s.a s.b) (hs : s.Warm g G)
    (m : g.Mod U.dim.val) (k : G.R) (k0 : 0 ≤ k) (mk : g.Mod k.val) :
    (∀ {x y}, s.Cell x y → ((P.slice x y).image U).dim.val =ₐ[g.v] k.val * s.muOn x y) ↔
    (∀ {x y}, s.Cell x y → (P.hl s ((P.slice x y).image U)).val =ₐ[g.v] k.val * s.nuOn x y) := by
  exact ((same_k (f:=s.muOn) (by intros; trop) hs.2.le (P.dimMass U) k).symm.trans
    ((u.dual p hs m).same (hs.dual.scale k0 mk) hs)).trans
    (same_k (f:=s.nuOn) (by intros; trop) hs.2.le (P.hlMass s U) k)

namespace Sized

variable {k : G.R}

theorem hl_slice_top (p : P.Sized s k) (hs : s.Warm g G) {x y : ℝˢ} (c : s.Cell x y) :
    (P.hl s (P.slice x y).range).val =ₐ[g.v] k.val * s.nuOn x y := by
  apply (Split.top.proportional p.toOn hs (p.dim_mod hs.1 ⊤) k p.k0 (by trop [p.klim])).mp _ c
  intro x y c
  change (P.slice x y).rank.val =ₐ[g.v] _
  rw [p.rank c]
  rtrop +ring [k.val*((G.res (s.muOn x y)).val - s.muOn x y)]

theorem hl_top (p : P.Sized s k) (hs : s.Warm g G) :
    (P.hl s ⊤).val =ₐ[g.v] k.val * s.nu := by
  rw [← s.nuOn_full, ← p.slice_image_all ⊤]
  exact p.hl_slice_top hs s.full

end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
