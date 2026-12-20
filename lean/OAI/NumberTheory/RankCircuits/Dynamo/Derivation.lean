module
public import OAI.NumberTheory.RankCircuits.Dynamo.Glaze

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


namespace Attentive

variable {v} {X : V.Pt} {t : ℝˢ} {c : 𝕜}
variable (p : v.Attentive) (w : v.Resists t c X)
include p w

private theorem combined :
    zR * (v.kin t (v.probe t X) - v.kin t X) ≤ₐ[uR]
      δ * (v.sweet t (v.loss t X) - v.live t (v.probe t X)) +
      (zR*(τ/uR^16))*X.d (v.probe t X) := by
  have a := p.filing w.watch (s:=tick) (by trop) w.lit
  have b := p.filing w.watch (s:= -tick) (by trop) w.lit
  rw [← sub_eq_add_neg t] at b
  have g := (a.mul_left_nonneg (z:=1-leanR) (by trop) (by trop)).add
    (b.mul_left_nonneg (z:=leanR) (by trop) (by trop))
  rw [kin_pair,kin_pair,sweet]
  convert g using 1 <;> ring


private theorem core_scaled :
    zR*δ*(c/3*v.slope2 t X) ≤ₐ[uR]
      δ*(v.sweet t (v.loss t X) - v.loss t X + δ*v.slope2 t X) +
      zR*δ*((τ/uR^16+τ/uR^11)*v.travel t X) := by
  have a := p.combined w
  have cost := w.cost
  have b := (p.drop w.lit).mul_left_nonneg (z:=zR*c/3) (by trop) (by trop)
  have m := (p.match_live w.lit).symm.le.mul_left_nonneg (z:=δ) (by trop) (by trop)
  have d := AlmostLE.of_le (g:=uR) (mul_le_mul_of_nonneg_left
    (w.resists (v.probe t X)) (show 0 ≤ zR by trop))
  rw [← v.travel_eq] at a d
  rw [show v.live t (v.probe t X) = v.live t X - δ*v.slope2 t X by
    trop only [v.slope_eq t X]] at a
  have g := ((a.add b).add m).add d
  rw [← show (∀ x y : 𝕜, x-y ≤ₐ[uR] 0 ↔ x ≤ₐ[uR] y) by
    intro _ _; constructor <;> (intro; trop)] at g ⊢
  convert g using 1
  ring


/-- Glazed kinetic comparison. -/
theorem core :
    ∃ e, e ≺ τ*(1+v.a t) ∧
      c/3*v.slope2 t X ≤
      v.a t - v.loss t X + τ*v.loss t X + δ*v.slope2 t X/zR +
      (τ/uR^16+τ/uR^11)*v.travel t X + e := by
  let err := v.sweet t (v.loss t X) - v.loss t X -
    zR*(v.a t - v.loss t X + τ*v.loss t X)
  have m : err ≺ zR*τ*(1+v.a t) := p.1.sweet_est w.watch w.price
  refine ⟨err/zR + τ/uR, by trop, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < zR*δ by trop)
  have e : zR ≠ 0 := by trop
  apply le_trans (b:=
    δ*(v.sweet t (v.loss t X) - v.loss t X + δ*v.slope2 t X) +
    zR*δ*((τ/uR^16+τ/uR^11)*v.travel t X) + zR*δ*(τ/uR))
    (by trop only [p.core_scaled w])
  unfold err; apply le_of_eq
  have u : 0 < uR := by trop
  field_simp
  ring


theorem bid :
    v.loss t X ≤ v.a t + 2*τ*(1+v.a t) + (τ/uR^9)^2/c := by
  obtain ⟨_,err,g⟩ := p.core w
  have cst := w.cost

  have q := v.travel_le t X
  let fee := (τ/uR^9)^2/c
  have m : δ*v.slope2 t X/zR + (τ/uR^16+τ/uR^11)*v.travel t X
      ≺ fee + c/3*v.slope2 t X := by unfold fee; trop only [q,cst]
  have n : 0 < fee ∧ 0 ≤ c/3*v.slope2 t X := by unfold fee; trop
  change _ ≤ _ + fee
  have eq : τ*v.loss t X =
      τ*(1+v.a t) - τ + τ*(v.loss t X - v.a t) := by ring
  have eq' : 2*τ*(1+v.a t) = 2*(τ*(1+v.a t)) := mul_assoc ..
  trop only [n,m,g,err,eq,eq']


omit w in
theorem slope_curve (b : Midwatch t) (a : v.a t =ₐ[2] 1) :
    v.slope2 t (v.curve t) ≤ₐ[2] 3 := by
  obtain ⟨e,m,g⟩ := p.core (v.resists_curve b)
  rw [← Voice.a,sub_self,zero_add] at g
  xtrop [v.travel_le t (v.curve t)]

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
