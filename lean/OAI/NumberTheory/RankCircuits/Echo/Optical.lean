/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Resume
public import OAI.NumberTheory.RankCircuits.Echo.Shadow
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

namespace Scroll
variable {p : HPrime} {w : ℝˢ} (u : Scroll k p w)

/-- Optical score along suffix chain. -/
def score (c : z.G.R) (X Z : k.space.Flag) (i : ℕˢ) : z.G.R :=
  let Q := (u.draw i).map X
  let F := (u.draw i).map Z;
  - (z.sec (u.v i)).dg F + c * F.d Q ^ 2 - F.tr

@[legal] theorem legal_score : Legal u.score := by unfold score; legal

theorem score_zero (c X Z) : u.score c X Z 0 = 0 := by
  have e := z.dim_V (u.filament 0).width
  have b : ∀ U : (z.V (u.v 0)).Sub, U = ⊥ := by
    intro U; apply Sub.dim_eq_zero.mp
    rtrop only [e,u.v_first,U.dim_le]
  have f (F : (z.V (u.v 0)).Flag) : F = 0 := by
    ext1; exact (b _).trans (b _).symm
  unfold score
  rw [f ((u.draw 0).map Z), f ((u.draw 0).map X)]
  simp [Curve.Bundle.dg,Flag.d]

variable [Tight]
variable {X Z : k.space.Flag} {A : (z.V w).Flag} {C : ℝˢ} {c : z.G.R}
variable (center : k.Pilot w X A) (clean : k.CleanFlag C Z)
variable (cn : 0 ≤ c) (cm : k.f.Mod c)
include center clean cn cm


theorem score_last :
    u.score c X Z u.n / z.G.res (u.v u.n)
      ≤ₐ[z.G.res k.f.v] k.height Z + c * Z.nd X ^ 2 - Z.ntr := by
  have debt (t) : k.f.Mod (k.debt (X.cut t)) := by trop only [center.paid t]
  unfold score
  rw [u.last Z,u.last X]
  dsimp only
  rw [sub_div,add_div,mul_div_assoc]
  have m : c ≼ₐ[z.G.res k.f.v] 1 := by rtrop only [cm]
  xtrop -triggers only [cn,m,u.span.height clean, u.span.d_sq clean center.fixed debt, u.span.tr clean]


theorem score_slope :
    ∃ i, i < u.n ∧
      (u.score c X Z (i+1) - u.score c X Z i) / z.G.res w
        ≤ₐ[z.G.res k.f.v] k.height Z + c * Z.nd X ^ 2 - Z.ntr := by
  have n : z.G.Mod u.n := by trop only [u.nmod]
  have l : Legal (u.score c X Z) := by legal
  obtain ⟨i,hi,e⟩ := l.nat_step u.npos n
  refine ⟨i,hi,?_⟩
  rw [u.score_zero,sub_zero] at e
  have np : 0 < z.G.res u.n := by
    have h : (1 : ℝˢ) ≤ u.n := by xtrop +cash only [u.npos]
    xrtrop only [n,h]
  have vp : 0 < z.G.res (u.v u.n) := by xrtrop only [u.span]
  have b := div_le_div_of_nonneg_right e vp.le
  have a : z.G.res (u.v u.n) = z.G.res u.n * z.G.res w := by
    rw [u.v_last,Scale.res_mul n (by trop only [u.small])]
  nth_rw 1 [a] at b
  rw [mul_div_mul_left _ _ np.ne'] at b
  trop -triggers only [b,u.score_last center clean cn cm]


theorem score_step {i} (hi : i < u.n) :
    let V := (u.draw (i+1)).map Z
    let F := (u.step hi).headGrade.map V
    let I := ((u.step hi).contact 1).map V;
    -(z.sec w).dg F + c * F.d A ^ 2 - I.tr
      ≤ₐ[z.G.res k.f.v] u.score c X Z (i+1) - u.score c X Z i := by
  dsimp only
  have mod (t) : z.r.Mod ((z.sec _).d (((u.draw (i+1)).map Z).cut t)) :=
    u.moderate _ (clean.cut t)
  have rfit : Z.Fits z.r := by
    obtain ⟨b,m,box⟩ := clean.fits; exact ⟨_,by trop only [m],box⟩
  have a := (u.step hi).charge_height 1 _ (rfit.map _) mod
  have one : barLength z 1 = 1 := by unfold barLength Scale.res'; xrtrop
  rw [one,one_mul,u.tail_map hi Z] at a
  have d := mul_le_mul_of_nonneg_left
    ((u.step hi).fork.d_sq ((u.draw (i+1)).map Z) ((u.draw (i+1)).map X)) cn
  rw [u.tail_map hi Z,u.tail_map hi X,mul_add] at d
  have t := (u.step hi).fork.tr ((u.draw (i+1)).map Z)
  rw [u.tail_map hi Z] at t


  have e : Twins k.f A ((u.step hi).headGrade.map ((u.draw (i+1)).map X)) :=
    Twins.of_cut center.fits ((center.fixed.fits.map _).map _) (u.centerHead center hi)
  have tr := (Twins.refl ((clean.fits.map (u.draw (i+1))).map (u.step hi).headGrade)).d_sq e
  have m : c ≼ₐ[z.G.res k.f.v] 1 := by rtrop only [cm]
  have gap : z.G.res k.f.v ≼ z.G.res z.r.v := by rtrop
  unfold score; dsimp only
  xrtrop only [a,d,t,tr,m,gap]

end Scroll
end OAI.NumberTheory.RankCircuits.SQ.Setup
