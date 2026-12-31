module

public import OAI.NumberTheory.Langlands.LMS.Stage.Plot.Diagonal
public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorJump
public import OAI.NumberTheory.Langlands.LMS.Stage.Output
public import OAI.NumberTheory.Langlands.LMS.DyadicMix
import OAI.NumberTheory.Langlands.LMS.Stage.PlotLaw
import OAI.NumberTheory.Langlands.LMS.Stage.ReflectProx
import OAI.NumberTheory.Langlands.EN.MixGeo
import OAI.NumberTheory.Langlands.ResidualBasic
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Producing output

Given a plot (over an anchor carried through a jump) and
the hypotheses listed, obtain `Output`. For Gaussianity on
local anchors, displacement law from zero is preserved under specialization.
The seed map is jump followed by the inverse plot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}

private theorem gaussian_sun {U : Row C} {x : S.G U} (hx : IsGauss₀ x) (p) :
    IsGauss₀ (S.sun p x) := by
  have h : IsSolar (0 : S.G U) 0 (fun y => S.sun p y) :=
    ⟨fun y => by rw [← dist_eq_d₂, ← dist_eq_d₂, (S.sun p).dist_zero],
      (S.sun p).map_shift, (S.sun p).monotone U⟩
  rw [IsGauss₀, h.displacement_base, (S.sun p).dist_zero]
  exact hx

namespace Plot

variable [CenterAPI.{0}] [JTheory.{0}] [HaveHeight.{0,0}] [HaveRuler.{0,0}] [Rack.LimitAPI]
  {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n}
  {j : Jump S T} {a : S.Anchor K} {R : Slice (a.jump j)}

theorem produce (M : Plot R) (h : R.Reflects) (hs : T.Stable)
    (hd : ∀ A, ((a.jump j).reg.row A).dim = 1)
    (hm : ∀ A k, DyadicMix 1 (M.map .gen (A := A)) k)
    (he : ∀ p {A} {x : S.sys p (a.reg.row A)}, (S.sys p).Centered x → R.keep p (j.map p x)) :
    Nonempty (Output j a) := by
  have := M.law hs.exactHeight

  have hg {A : Lab K} (x : State M.W.gen A) : IsGauss₀ (M.map .gen x) :=
    (DyadicMix.at_zero.mp (hm A 0)).2 x
  have ha (A) (t) (p) : IsGauss₀ (M.map p (anchor _ A t)) := by
    have hf := hg (anchor _ A t)
    rw [M.map_anchor] at hf ⊢
    exact gaussian_sun hf p
  let geo (p) : LiftGeo (M.W.geo p) (T.sys p) (a.reg.seq j.reg) :=
    { map := M.map p
      centered := M.centered p
      dim := hd
      map_zero := M.map_zero p
      map_push := M.map_push p
      map_tens := M.map_tens p
      hasResidual A := .of_iso (M.isometry p A)
      dist_anchor _ _ := M.norm_map ..
      gaussian_anchor A t := by rw [← M.norm_map p]; exact ha A t p }
  let L : Lift M.W T (a.reg.seq j.reg) :=
    { geo := geo
      wt := M.wt
      gen_isometric := M.dist_map .gen
      map_sunAt := M.map_sunAt
      height := M.h_map
      map_minimizer _ hr _ z := M.map_minimizer h hr z
      gaussian x := by rw [← M.norm_map .gen]; exact hg x }
  let seed (p) {A : Lab K} (x : S.sys p (a.reg.row A)) : State (M.W.geo p) A :=
    Function.invFun (M.map p) (j.map p x)
  have lift (p) {A : Lab K} {x : S.sys p (a.reg.row A)} (hx : a.Admit p x) :
      M.map p (seed p x) = j.map p x :=
    Function.invFun_eq ((M.mem_range p).mpr ⟨he p hx.1, (a.parallel_jump j p hx.1).mpr hx.2⟩)
  have eq (p) {A : Lab K} {x : S.sys p (a.reg.row A)} {y : State (M.W.geo p) A}
      (hxy : j.map p x = M.map p y) : seed p x = y := by
    unfold seed
    rw [hxy]
    exact Function.leftInverse_invFun (M.injective p) y
  exact ⟨{
    W := M.W
    L := L
    isometric p := M.dist_map p
    mixes := L.mixes_iff.mpr hm
    law := inferInstance
    splitCost := M.splitCost h hs
    split := M.split_law h hs
    strongSwap := M.strongSwap h hs
    rate p A := (M.rate p A).trans (a.rate_jump j A)
    seed := seed
    map_seed p := lift p
    seed_zero p A := eq p (by rw [M.map_zero, j.map_zero])
    dist_seed p _ _ _ hx hy := by
      rw [← M.dist_map, lift p hx, lift p hy, j.dist_map p hx.1 hy.1]
    lon_seed p _ _ hx := by rw [← M.lon_map, lift p hx, a.lon_jump j p hx.1]
    seed_anchor p A t := eq p (by rw [M.map_anchor, a.orbit_jump]; rfl)
    seed_act p _ _ e _ hx := eq p (by rw [M.map_push, lift p hx, j.map_act p _ hx.1]; rfl)
    seed_mul p _ _ _ _ hx hy := eq p (by
      rw [M.map_tens, lift p hx, lift p hy]
      exact j.map_regMul p a.reg hx.1 hy.1)
    seed_sun p _ _ hx := eq p (by rw [M.map_sunAt, lift .gen hx, j.map_sun p hx.1])
    seed_dilate t _ _ hx := eq .gen (by rw [M.map_dilate, lift .gen hx, j.map_dilate hx.1])
    height_le hx := by rw [← M.h_map, lift .gen hx]; exact j.h_le hx.1
  }⟩

end Plot
end OAI.NumberTheory.Langlands.LMS.Stage
