/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.PondView
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Arena
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}

namespace HX.Obj.Flag

variable (X Y : V.Flag)

lemma chordSq_d : X.chordSq Y = X.d Y ^ 2 := by rw [chordSq_eq,d_sq_pair]
lemma pondSq_tail : X.pondSq Y = X.tail Y 0 ^ 2 :=
  (by rw [tail,finePt,finePt, Arena.Obj.pondSq_project,V.read_fine])

lemma nd_sq_chord : X.nd Y ^ 2 = X.chordSq Y / V.volumeUnit := by rw [nd_sq,chordSq_d]
lemma ntail_sq_pond : X.ntail Y 0 ^ 2 = X.pondSq Y / V.volumeUnit :=
  by rw [ntail_sq,pondSq_tail]

end HX.Obj.Flag

namespace Pas

structure Spill (g : Scale) (c : G.R) (X Y : V.Flag) (X' Y' : W.Flag) : Prop where
  le : g ≤ G
  nn : 0 ≤ c
  fx : X.Fits g
  fy : Y.Fits g
  cut (t u : ℝˢ) (h : u ≤ t) :
    (X.cut t).leak (Y.cut u) / V.volumeUnit ≤ₐ[G.res g.v]
      c * ((X'.cut t).leak (Y'.cut u) / W.volumeUnit)


namespace Spill

variable {c : G.R} {X Y : V.Flag} {X' Y' : W.Flag} (h : Spill g c X Y X' Y')
include h

lemma ntail_sq :
    X.ntail Y 0 ^ 2 ≤ₐ[G.res g.v] c * X'.ntail Y' 0 ^ 2 := by
  rw [Flag.ntail_sq_pond,Flag.ntail_sq_pond]
  pond t u
  by_cases a : Piece.Layer.bothSmall (G.res g.v) t u
  · right; refine ⟨?_,a⟩
    rw [Flag.stain_id,Flag.stain_id]
    split
    · rename_i p
      rw [mul_div_assoc,mul_div_assoc,mul_left_comm c]
      exact (h.cut _ _ (by trop only [p])).mul_left_nonneg (by norm_num) (by trop only)
    · simp only [zero_div,mul_zero]
      exact AlmostLE.refl _
  · left; rw [h.fx.stain_eq_zero h.fy a (by rtrop only [h.le]),zero_div]
    exact mul_nonneg h.nn (div_nonneg (Flag.bleed_nonneg_stain ..) W.volumeUnit_pos.le)

lemma nd_sq (k : Spill g c Y X Y' X') :
    X.nd Y ^ 2 ≤ₐ[G.res g.v] c * X'.nd Y' ^ 2 := by
  rw [Flag.nd_sq_chord,Flag.nd_sq_chord,Flag.chordSq,Flag.chordSq,
    add_div,add_div, mul_add]
  simp only [← Flag.ntail_sq_pond]
  exact h.ntail_sq.add k.ntail_sq


omit h in
lemma root {a b k : G.R} (pb : 0 ≤ b) (p : 0 ≤ c)
    (h : a^2 ≤ₐ[k] c * b^2) :
    a ≤ₐ[k] c.sqrt * b := by
  let d := c.sqrt * b
  have e : d^2 = c * b^2 := by cash [c.sqrt_props]
  have q : 0 ≤ d := by cash [c.sqrt_props]
  have l : (max (a-d) 0)^2 ≤ max (a^2 - d^2) 0 := by cash [a-d]
  rw [← e] at h
  change a ≤ₐ[k] d
  trop only [h,l]


lemma ntail :
    X.ntail Y 0 ≤ₐ[G.res g.v] c.sqrt * X'.ntail Y' 0 :=
  root (Pt.tail_nonneg ..) h.nn h.ntail_sq

lemma nd (k : Spill g c Y X Y' X') :
    X.nd Y ≤ₐ[G.res g.v] c.sqrt * X'.nd Y' :=
  root (Pt.d_nonneg ..) h.nn (h.nd_sq k)

lemma nowe :
    X.nowe Y 0 ≤ₐ[G.res g.v] c * X'.nowe Y' 0 := by
  rw [Flag.nowe_zero,Flag.nowe_zero]
  layer t
  rcases eq_or_ne ((X.cut t).leak (Y.cut t)) 0 with e|n
  · left
    rw [e,zero_div]
    exact mul_nonneg h.nn (div_nonneg (Sub.leak_nonneg ..) W.volumeUnit_pos.le)
  right
  refine ⟨h.cut t t le_rfl, ?_⟩
  obtain ⟨a,ma,x⟩ := h.fx
  obtain ⟨b,mb,y⟩ := h.fy
  have l : t ≤ a := le_of_not_gt fun e => n (by simp [x.high e])
  have r : -b < t := lt_of_not_ge fun e => n (by simp [y.low e])
  rtrop only [l,r,h.le,ma,mb]

lemma nd₁ (k : Spill g c Y X Y' X') :
    X.nd₁ Y ≤ₐ[G.res g.v] c * X'.nd₁ Y' := by
  unfold Flag.nd₁ Pt.d₁
  rw [mul_add]
  exact h.nowe.add k.nowe

end Spill


namespace Spill

/-- Normalize a raw cross-inequality. Source size may be tiny. -/
lemma normalize {k a b c : G.R} (x y : V.Sub) (u v : W.Sub)
    (pos : 0 < a)
    (l : 1 ≼ₐ[k] a * V.volumeUnit)
    (vol : b * W.volumeUnit ≤ₐ[k] c * (a * V.volumeUnit))
    (leak : a * x.leak y ≤ₐ[k] b * u.leak v) :
    x.leak y / V.volumeUnit ≤ₐ[k] c * (u.leak v / W.volumeUnit) := by
  let f := u.leak v / W.volumeUnit
  have np : 0 ≤ f := div_nonneg (Sub.leak_nonneg ..) W.volumeUnit_pos.le
  have sm : f ≼ₐ[k] 1 := by
    have j : f ≤ 1 := (div_le_one W.volumeUnit_pos).mpr
      ((u.leak_le_dim v).trans (u.dim_le.trans W.dim_le_volumeUnit))
    trop only [np,j]
  have j : a * x.leak y ≤ₐ[k] c * (a * V.volumeUnit) * f := by
    apply leak.trans
    rw [show u.leak v = W.volumeUnit * f from
      (mul_div_cancel₀ _ W.volumeUnit_pos.ne').symm, ← mul_assoc]
    exact vol.mul_right_nonneg np sm
  have p := mul_pos pos V.volumeUnit_pos
  have r := j.mul_right_nonneg (inv_nonneg.mpr p.le) (by trop only [p,l])
  rw [show a * x.leak y * (a * V.volumeUnit)⁻¹ = x.leak y / V.volumeUnit by
        rw [mul_inv]; field_simp,
      mul_right_comm _ f, mul_inv_cancel_right₀ p.ne'] at r
  exact r

end Spill
end Pas
end OAI.NumberTheory.RankCircuits
