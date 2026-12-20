/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Increment
public import OAI.NumberTheory.RankCircuits.Lens.Sized
public import OAI.NumberTheory.RankCircuits.Lens.Total

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {s : Slot} {P : RadialView X} {k : G.R}

namespace RadialView.Sized
variable (p : P.Sized s k) {x y : ℝˢ} {U : X.Sub}
include p

theorem dim_density (m : s.Mod G) (c : s.Cell x y) (h : U ≤ (P.slice x y).range) :
    U.dim.val ≼ s.muOn x y := by
  have d : U.dim ≤ k * G.res (s.muOn x y) := by rw [← p.rank c]; exact Obj.Sub.dim_mono h
  rtrop [U.dim_nonneg,p.klim]

theorem len_density (m : s.Mod G) (c : s.Cell x y) (U : X.Sub) :
    (P.lenUp U y).val - (P.lenUp U x).val ≼ s.muOn x y := by
  rtrop only [p.len_increment U c.2.1,p.dim_density m c (P.gain_range U x y)]

theorem hl_density (m : s.Mod G) (hs : s.InRange G) (c : s.Cell x y) (U : X.Sub) :
    (P.hlUp s U y).val - (P.hlUp s U x).val ≼ s.nu * (s.muOn x y / s.mu) := by
  rtrop [p.hl_increment U c.2.1 s,p.hl_nonneg (P.gain U x y),p.hl_le hs (P.gain U x y),
    p.dim_density m c (P.gain_range U x y),s.b_le]


theorem clip (x : ℝˢ) : P (s.clip x) = P x := by
  unfold Slot.clip
  rw [← p.comp,p.right,HX.Hom.id_comp]
  rcases le_total s.a x with l|l
  · rw [max_eq_right l]
  · have e := p.comp s.a x
    rw [min_eq_right l,p.left] at e
    rw [max_eq_left l,p.left,← e]
    ext; simp

theorem len_mass (good : s.Good G) (U : X.Sub) {E : ℝˢ} (e : 0 < E) (m : G.Mod E⁻¹) :
    s.AsMass G (fun x => (P.lenUp U x).val) s.mu E := by
  have lp : Legal P := p.legal
  refine .of_monotone s.mu_pos (by trop) e m good (by trop)
    (by intro x; rw [lenUp,p.clip]; rfl) (p.lenUp_mono U) ?_
  intro x y c
  trop [p.len_density good.1 c U,s.muOn_nonneg c.2.1]

theorem hl_mass (good : s.Good G) (hs : s.InRange G) (U : X.Sub)
    {E : ℝˢ} (e : 0 < E) (m : G.Mod E⁻¹) :
    s.AsMass G (fun x => (P.hlUp s U x).val) s.nu E := by
  have lp : Legal P := p.legal
  refine .of_monotone s.nu_pos (by trop) e m good (by trop)
    (by intro x; rw [hlUp,p.clip]; rfl) (p.hlUp_mono U) ?_
  intro x y c
  trop [p.hl_density good.1 hs c U,s.muOn_nonneg c.2.1]

end RadialView.Sized
end OAI.NumberTheory.RankCircuits.Square
