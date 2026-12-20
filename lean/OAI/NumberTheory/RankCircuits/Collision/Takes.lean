/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ticketed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

omit [PlaceAPI] in
private lemma scale_sum {G : Scale} {J : NSA.Obj.{0}} [G.Small J] (a b : G.R)
    (f g : J → G.R) (hf : Legal f) (hg : Legal g) (e : ∀ x, a*f x=b*g x) :
    a*Scale.sum f=b*Scale.sum g := by
  rw [← Scale.sum_mul a hf, ← Scale.sum_mul b hg,funext e]

variable {I E : Type} (L : Layout I E) (leg : L.Legal (airspace z))
  (j : L.d.Run) (χ : Color) (e : E)

include R in
lemma dues (i k : I × Bool) :
    z.main.G.res ((L.board z j ε).α i * (L.board z j ε).α k) =
      z.main.G.ofReal (L.d.tag j) ^ 2 *
        (z.main.G.ofReal (L.slot i).α / z.main.G.res ε) *
        (z.main.G.ofReal (L.slot k).α / z.main.G.res ε) := by
  simp only [Layout.board_α,Recipe.alpha_some,std_mul]
  have he := R.tangent
  rw [Scale.res_mul,Scale.res_div,Scale.res_div,Scale.res_mul,Scale.res_mul]
  · simp only [Scale.res_std]; ring
  all_goals trop

variable [z.main.G.Small R.dial.Arc]

lemma take_eq :
    (R.trip L leg j e).reward (L.center F j ε) (L.ideals F j ε χ) / z.main.G.res ε ^ 2 =
    z.main.G.ofReal (L.d.tag j) ^ 2 *
      Scale.sum (fun x => z.main.G.res (L.chart R.dial e).mesh.ℓ *
        R.postFee (L.chart R.dial e) L.d j χ x) := by
  rw [Board.Edge.reward,R.dues L j,
    mul_div_right_comm]
  have := (R.trip L leg j e).small_G
  refine scale_sum _ _ _ _ (by legal) (by legal) ?_
  let T := R.trip L leg j e
  let C := L.chart R.dial e
  intro x
  unfold postFee cents
  let v := T.rate (L.center F j ε) (L.ideals F j ε χ) x
  let w := z.main.G.res C.mesh.ℓ
  let a := z.main.G.ofReal C.q.α / z.main.G.res ε
  let b := z.main.G.ofReal C.r.α / z.main.G.res ε
  let s := z.main.G.ofReal (L.d.tag j) ^ 2
  let t := z.main.G.res ε ^ 2
  let n := (T.node x).dim
  change s * a * b / t * (n * v) = s * (w * (a * b * n / w * (v/t)))
  have h : w ≠ 0 := by unfold w; rtrop [R.arc,R.arc_width C]
  linear_combination -(s*a*b*n*(v/t)) * mul_inv_cancel₀ h


omit [PlaceAPI] in
private lemma tag_sq_transfer {G : Scale} {x : ℝ} {y : G.R} (h : G.ofReal x ≤ₐ[2] y) (s : ℝ) :
    G.ofReal (s^2*x) ≤ₐ[2] (G.ofReal s)^2 * y := by
  rw [St.cast_mul,St.cast_pow]
  have c : 0 ≤ G.ofReal s^2 ∧ G.ofReal s^2 ≼ 1 := by rtrop
  generalize (G.ofReal s)^2 = a at *
  trop +ring only [h,c,a*(G.ofReal x-y)]

lemma take_bound (tk : R.Ticketed (L.chart R.dial e) L.d j χ (leg.edges e).1) :
    z.main.G.ofReal (L.d.load j ^ 2 *
      (L.slot (L.step e).low).reward (L.slot (L.step e).high) L.d R.tracks χ (L.step e).q)
      ≤ₐ[2] (R.trip L leg j e).reward (L.center F j ε) (L.ideals F j ε χ) /
            z.main.G.res ε ^ 2 := by
  rw [R.take_eq,Recipe.load, div_pow, div_mul_eq_mul_div, mul_div_assoc]
  exact tag_sq_transfer (tk.harvest R _ _ _ _ _) _


omit [PlaceAPI] [z.main.G.Small R.dial.Arc] in
private lemma cast_sum_transfer {G : Scale} {f : E → ℝ} {g : E → G.R}
    (h : ∀ e, G.ofReal (f e) ≤ₐ[2] g e) (s : Finset E) :
    G.ofReal (∑ e ∈ s, f e) ≤ₐ[2] ∑ e ∈ s, g e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, St.cast_zero]; trop
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, St.cast_add]
    exact (h a).add ih

omit [z.main.G.Small R.dial.Arc] in
lemma takes [Fintype E]
    (tk : ∀ e, R.Ticketed (L.chart R.dial e) L.d j χ (leg.edges e).1) :
    std (L.d.load j ^ 2 * L.reward R.tracks χ) ≤ₐ[2]
      ((R.trips L leg j).reward (L.center F j ε) (L.ideals F j ε χ)).val / ε ^ 2 := by
  suffices z.main.G.ofReal (L.d.load j ^ 2 * L.reward R.tracks χ) ≤ₐ[2]
      (R.trips L leg j).reward (L.center F j ε) (L.ideals F j ε χ) /
        z.main.G.res ε ^ 2 by
    have h := R.tangent
    rw [← Scale.res_val ((R.trips L leg j).reward _ _),
        ← Scale.res_pow, ← Scale.res_div] at this
    · rtrop
    all_goals trop
  have : z.main.G.Small R.dial.Arc := R.dial_small (by trop)
  rw [Layout.reward, Finset.mul_sum, Board.Routes.reward, Finset.sum_div]
  exact cast_sum_transfer (fun e => R.take_bound L leg j χ e (tk e)) _

end Compass
end OAI.NumberTheory.RankCircuits.Collision
