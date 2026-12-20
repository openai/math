module
-- OAI.NumberTheory.EllipticRank: discrete Sample.

public import OAI.NumberTheory.RankCircuits.Ramp.Grid

/-!
Discrete calibration of Ramp speed. By smoothing and polygon,
stationarity of grid step energy gives a quartic displacement
estimate with a common speed; determine that speed at leading
order using the macro prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

open Arena.Pt
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Sample

def jump (s : Sample V) (x y : ℝˢ) : ℝˢ := ((s.curve x).d (s.curve y)).val

@[trop_trigger jump] theorem jump_nonneg (s : Sample V) (x y) : 0 ≤ s.jump x y :=
  d_nonneg ..

def unit (s : Sample V) : ℝˢ := (s.jump 0 mesh / mesh)^2

theorem unit_law (s : Sample V) : s.jump 0 mesh ^ 2 = s.unit * mesh^2 := by
  rw [unit, ← mul_pow, div_mul_cancel₀ _ mesh_pos.ne']

@[trop_trigger unit] theorem unit_bound (s : Sample V) :
    0 ≤ s.unit ∧ s.unit ≼ 1 := by
  have k := s.start
  unfold unit jump
  rtrop [s.big]

/-- Scalar input precision assumptions. -/
structure Calibrating (s : Sample V) : Prop where
  stationary {i} (p : i < count) :
    s.jump (tick i) (tick (i+1))^2 =ₐ[Q 850] s.jump 0 mesh ^ 2
  pick {z} (p : 0 ≤ z) (b : z ≤ reach) : s.curve z = s.path (hval (pickTick z))
  far :
    s.jump 0 reach ^ 2 - reach ^ 2 / 2 ≺ reach ^ 2

namespace Calibrating
variable {s : Sample V} (h : Calibrating s)
include h

@[trop_unfold] private def lo (s : Sample V) := s.unit * mesh^2 - (Q 840)⁻¹
@[trop_unfold] private def hi (s : Sample V) := s.unit * mesh^2 + (Q 840)⁻¹

private theorem edges {i} (p : i < count) :
    g.res (lo s) ≤ (s.path i).d (s.path (i+1)) ^ 2 ∧
    (s.path i).d (s.path (i+1)) ^ 2 ≤ g.res (hi s) := by
  have a := h.stationary p
  rw [s.unit_law] at a
  unfold jump at a
  unfold path
  constructor <;> rtrop [s.big]

private theorem poly {n} (p : n ≤ count) :
    (n:ℝˢ)^2 * (lo s - 6*(n:ℝˢ)^2*fault^2) ≤ₐ[g.v] s.jump 0 (tick n) ^ 2 ∧
    s.jump 0 (tick n) ^ 2 ≤ₐ[g.v] (n:ℝˢ)^2 * hi s := by
  have hn := s.steps_mod p
  have := s.big
  unfold jump
  constructor
  · have r : g.res ((n:ℝˢ)^2 * (lo s - 6*(n:ℝˢ)^2*fault^2)) ≤
        (s.path 0).d (s.path n) ^ 2 := by
      rw [Scale.res_mul (by trop) (by trop),
        Scale.res_sub (by trop) (by trop),
        Scale.res_mul (by trop) (by trop),
        Scale.res_mul (by trop) (by trop), Scale.res_pow hn, Scale.res_pow (by trop),
        show g.res 6 = 6 by rtrop]
      exact Polygon.chord_sq_lower _ s.legal_path _ hn s.fault_pos
        (fun i hi => s.path_bound i (hi.trans_le p)) _ (fun _ hi => (h.edges (hi.trans_le p)).1)
    rw [s.path_zero,path] at r
    rtrop
  · have r : (s.path 0).d (s.path n)^2 ≤ g.res ((n:ℝˢ)^2 * hi s) := by
      rw [Scale.res_mul (by trop) (by trop), Scale.res_pow hn]
      exact Polygon.chord_sq_upper _ s.legal_path _ hn _ (fun _ hi => (h.edges (hi.trans_le p)).2)
    rw [s.path_zero,path] at r
    rtrop

theorem tick_poly {n} (p : n ≤ count) :
    s.unit * tick n ^ 2 - 9600*tick n^4/span^2 ≤ₐ[Q 790] s.jump 0 (tick n) ^ 2 ∧
    s.jump 0 (tick n) ^ 2 ≤ₐ[Q 790] s.unit * tick n ^ 2 := by
  have e₁ : (n:ℝˢ)^2 * (lo s - 6*(n:ℝˢ)^2*fault^2) =
      (s.unit * tick n ^ 2 - 9600*tick n^4/span^2) - (n:ℝˢ)^2 * (Q 840)⁻¹ := by
    unfold lo fault tick; ring
  have e₂ : (n:ℝˢ)^2 * hi s = s.unit * tick n ^ 2 + (n:ℝˢ)^2 * (Q 840)⁻¹ := by
    unfold hi tick; ring
  have nn : (0:ℝˢ) ≤ n ∧ (n:ℝˢ) ≤ count := ⟨by cash, by cash⟩
  have k := h.poly p
  rw [e₁,e₂] at k
  trop only [nn,s.big,k]

theorem normalized : s.unit - 1/2 ≺ 1 := by
  have k := h.tick_poly (n:=count) le_rfl
  rw [← reach] at k
  have eq : (s.unit - 1/2)*reach^2 = s.unit*reach^2 - reach^2/2 := by ring
  trop [h.far]

theorem bound {z} (p : 0 ≤ z) (b : z ≤ reach) :
    s.unit * z ^ 2 - 10000*z^4/span^2 ≤ₐ[Q 790] s.jump 0 z ^ 2 ∧
    s.jump 0 z ^ 2 ≤ₐ[Q 790] s.unit * z ^ 2 := by
  let n := hval (pickTick z)
  obtain ⟨hn,l,u,_⟩ : n ≤ _ ∧ tick n ≤ _ ∧ _ < tick n + mesh ∧ _ := pick_eq p b
  have t := tick_nonneg n
  have k := h.tick_poly hn
  rw [show s.jump 0 z = s.jump 0 (tick n) by rw [jump,h.pick p b]; rfl]
  have main : s.unit*z^2 =ₐ[Q 790] s.unit*tick n^2 := by
    unfold AlmostEq
    rw [← mul_sub, sq_sub_sq]
    trop
  have cost : 9600*tick n^4/span^2 ≤ 10000*z^4/span^2 := by
    cash only [l,t]
  trop only [main,k,cost]

end Calibrating
end Sample

end OAI.NumberTheory.RankCircuits.Ramp
