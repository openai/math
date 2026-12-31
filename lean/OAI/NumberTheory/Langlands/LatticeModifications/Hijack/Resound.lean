module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Radial clearance through the hijack probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates EN Real
set_option autoImplicit false

universe u
variable {B u h E η α ρ M C ε : ℝ}

theorem Hum.tiny (b : Hum α ρ C ε) : α ≤ ε / 10 := by
  have := b.narrow
  nlinarith [mul_nonneg b.αpos.le b.Cpos, mul_le_mul_of_nonneg_left b.εle b.εpos.le]

namespace Brew

variable (b : Brew B u h E η α ρ M C ε)

include b in
theorem upos : 0 < u :=
  pos_of_mul_pos_right (b.hpos.trans_le b.duration.2) b.big.pos.le

include b in
theorem mass_pos : 0 < M := (one_div_pos.mpr b.big.pos).trans_le b.heavy

end Brew

namespace Sound.Right

variable {K : LabelKit} {G : Geo K} {A : Lab K} {m : Micro}

variable {L : Sound G A} {y : Echo G A}
    (yr : L.Right m y E h ρ α M C η) (b : Brew B u h E η α ρ M C ε)

local notation "r" => workerClock m
include yr b

theorem size : √r * dist 0 (L.trip 2) ≤ B^3 * u := by
  have hb := b.big.pos
  have hu := b.upos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  have k := sub_le_iff_le_add'.mp (abs_le.mp (yr.norm (s := 2) (by constructor <;> norm_num))).2
  refine k.trans (le_trans (b := B^2 * (2*h)^2 + 1/B^100*h^2) ?_ ?_)
  · apply add_le_add (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right b.error (sq_nonneg _))
    apply le_trans (sub_le_self _ (mul_nonneg _ yr.diff_nonneg)) b.cost
    exact sub_nonneg.mpr (pow_le_one₀ b.ratio.1 b.ratio.2)
  · growth [b.big,b.hpos,b.duration.2,hu]

theorem echo_tip (he : y.energy m = E) :
    9/4 * r * dist (y.point (2*h)) (L.trip 2)^2 / h^2 ≤
      9*(1-ρ)^2 * L.diff + 12 * (1/B^100) := by
  have hh := b.hpos
  have k := y.dir.dist_ray_sq_le 0 (L.trip 2) (show 0 ≤ 2*h by positivity)
  rw [y.dir_ray (by positivity), y.speed,
    show y.dir.busemann 0 (L.trip 2) = -y.cash (L.trip 2) from (neg_neg _).symm] at k
  apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
  unfold Echo.energy at he
  have n := (abs_le.mp (yr.norm (s := 2) (by constructor <;> norm_num))).2
  have hb : 0 ≤ 1/B^100*h^2 := by positivity
  linear_combination
    (9/4*r)*k + 9*h*yr.guard + (9/4)*n + 9*h^2*he +
      (45/4*h^2)*b.error + (3/4)*hb

variable {a : ℝ}

private lemma earn (ha : 1 ≤ a) (hw : a*ε = 8) :
    (1+a)*((1-ε)*(α*M)) + 2*α*M ≤ a*L.gain := by
  have hs := b.αpos
  have hm := b.mass_pos
  have ha' := zero_le_one.trans ha
  have earn : (1-α)*(α*M) ≤ L.gain := by
    apply le_of_mul_le_mul_left _ (add_pos one_pos hs)
    apply le_trans _ yr.gain
    linarith only [show 0 ≤ α^3*M by positivity]
  have d : 2+(1+a)*(1-ε) ≤ a*(1-α) := by
    nlinarith [mul_le_mul_of_nonneg_left b.tiny ha', b.εpos]
  linear_combination α*M*d + a*earn

private lemma shock (ha : 1 ≤ a) (hw : a*ε = 8) :
    (a+a^2)/2 * (9*(1-ρ)^2 * L.diff) ≤ α*M := by
  have hs := b.αpos
  have hm := b.mass_pos
  have ha' := zero_le_one.trans ha
  have hc : 10^9 * α * C ≤ ε^2 := by
    linarith [b.narrow]
  have ha'' : (a+a^2)/2 ≤ a^2 := by nlinarith
  calc
    _ ≤ a^2 * (9*(32*α)^2 * (C*M)) := by
      have := yr.diff_nonneg
      have := b.ratio.2
      gcongr
      · exact b.fast
      · exact yr.diff_cap
    _ ≤ α*M := by
      have e := mul_le_mul_of_nonneg_left hc (show 0 ≤ a^2 * α * M by positivity)
      have e' := congrArg (fun x => x^2 * (α * M)) hw
      linarith only [e,e',mul_nonneg hs.le hm.le]

omit yr in
private lemma error (ha : 1 ≤ a) (hw : a*ε = 8) :
    1/B^10 + a*(u/B^3)/h +
      ((a+a^2)/2*12 + a/8) * (1/B^100) ≤ α*M := by
  have s : α ≤ 1 := by linarith [b.tiny,b.εle]
  growth [b.big,b.hpos,b.αpos,b.εpos,b.εle,s,b.pitch,b.heavy,b.upos,b.duration.1,ha,hw,b.mass_pos]

lemma clear (he : y.energy m = E) {loss : ℝ} (hloss : loss ≤ (1-ε)*(α*M))
    (ha : 1 ≤ a) (hw : a*ε = 8) :
    let D := 9/4 * r * dist (y.point (2*h)) (L.trip 2)^2 / h^2
    let S := r * dist 0 (L.trip 2)^2 / (4*h^2)
    E/2 + 1/B^10 + (1^2*E + a*1*(E-S+D) + a^2*D)/2 ≤
      (1+a)*(E-loss) - a * (L.rebate E h ρ + u/B^3)/h := by
  intro D S
  have ha' := zero_le_one.trans ha
  have hh := b.hpos
  have s : E - 2*(1-ρ)*L.diff - (1/B^100)/4 ≤ S := by
    apply (le_div_iff₀ (by positivity)).mpr
    have n := (abs_le.mp (yr.norm (s := 2) (by constructor <;> norm_num))).1
    have := yr.diff_nonneg
    have waste : 0 ≤ 4*(1-ρ)^2 * L.diff * h^2 := by positivity
    linear_combination n + h^2*b.error + waste
  rw [mul_add a (L.rebate ..), add_div _ _ h, rebate,
    ← mul_assoc a _ h, mul_div_cancel_right₀ _ hh.ne']
  have e := earn yr b ha hw
  have k := shock yr b ha hw
  have er := error b ha hw
  have dd := yr.echo_tip b he
  change D ≤ _ at dd
  linear_combination (1+a)*hloss + (a/2)*s + ((a+a^2)/2)*dd + e + k + er

theorem fits (he : y.energy m = E) {n : Net G A} (hs : Subsingleton n.Idx)
    (hn : ∀ i, n.ray i = y ∧ n.loss i ≤ (1-ε)*(α*M)) :
    (L.probe E h ρ).Fits n m B u E where
  single := hs
  size := yr.size b
  clear i := by
    have ha : 1 ≤ 8/ε := (le_div_iff₀ b.εpos).mpr (by linarith [b.εle])
    refine ⟨h,1,8/ε,b.hpos,zero_le_one,zero_le_one.trans ha, ?_⟩
    rw [(hn i).1]
    exact yr.clear b he (hn i).2 ha (div_mul_cancel₀ _ b.εpos.ne')


private lemma slip {s} (hs : s ∈ Set.Icc 0 2) :
    r * dist (interp 0 (L.trip 2) (s/2)) (L.trip s)^2 ≤ 2 / B^100 * h^2 := by
  have hs' : 0 ≤ s/2 := by linarith [hs.1]
  have hs'' : s / 2 ≤ 1 := by linarith [hs.2]
  have hz : 0 ≤ 1 - s/2 := by linarith
  have k := dist_interp_sq_le 0 (L.trip 2) (L.trip s) hs' hs''
  rw [dist_comm (L.trip 2)] at k
  have n := (abs_le.mp (yr.norm hs)).2
  have m₂ := (abs_le.mp (yr.norm (s := 2) (by constructor <;> norm_num))).1
  have adj : 0 ≤ (1-s/2*(1-s/2)) * (1/B^100) * h^2 :=
    mul_nonneg (mul_nonneg (by nlinarith) (by positivity)) (sq_nonneg _)
  linear_combination r*k + (1-s/2)*n + s/2*yr.metric hs + (s/2*(1-s/2))*m₂ +
    ((1+s/2*(1-s/2))*h^2)*b.error + adj

variable {x : Echo G A} (hx : x.energy m ≤ B^2)

include hx

private lemma cash_slip {s} (hs : s ∈ Set.Icc 0 2) :
    |r * x.cash (interp 0 (L.trip 2) (s/2)) - r * x.cash (L.trip s)| ≤ u/B^20 := by
  have hb := b.big.pos
  have hu := b.upos
  let v := interp 0 (L.trip 2) (s/2)
  have e : |x.cash v - x.cash (L.trip s)| ≤ dist v (L.trip s) * dist x.dir 0 := by
    change |-x.dir.busemann 0 v - -x.dir.busemann 0 _| ≤ _
    rw [neg_sub_neg,x.dir.busemann_sub]
    exact x.dir.abs_busemann ..
  rw [← mul_sub, abs_mul, abs_of_pos (workerClock_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left e (workerClock_pos _).le)
  apply le_of_sq_le_sq _ (by positivity)
  unfold Echo.energy at hx
  rw [← x.speed] at hx
  calc
    _ = (r * dist v (L.trip s)^2) * (r * dist x.dir 0 ^ 2) := by ring
    _ ≤ (2 / B^100 * h^2) * B^2 :=
      mul_le_mul (slip yr b hs) hx (by positivity) (by positivity)
    _ ≤ _ := by growth [b.big,b.hpos,b.upos,b.duration.2]

variable {price : ℝ} (hx' : L.Asks m E h ρ α η x price)
include hx'

theorem pay {s} (hs : s ∈ Set.Icc (1-α) (1+α)) :
    |(L.probe E h ρ).price m x s - price| ≤ u/B^10 := by
  have e := cash_slip yr b hx (s := s) ⟨by linarith [hs.1,b.tiny,b.εle],
    by linarith [hs.2,b.tiny,b.εle]⟩
  change |r * x.cash (interp 0 (L.trip 2) (s/2)) - s * L.rebate E h ρ - price| ≤ _
  rw [sub_sub]
  apply le_trans (abs_sub_le _ (r * x.cash (L.trip s)) _)
  refine (add_le_add e ((hx' _ hs).trans
    (mul_le_mul_of_nonneg_right b.error b.hpos.le))).trans ?_
  growth [b.big,b.hpos,b.duration.2,b.upos]

theorem sells :
    (L.probe E h ρ).Live m B u x ∧ |(L.probe E h ρ).price m x 1 - price| ≤ u/B^10 := by
  have hs := b.αpos
  have e := pay yr b hx hx' (s := 1) (by constructor <;> linarith)
  refine ⟨⟨α,hs,by linarith [b.tiny,b.εle],?_⟩,e⟩
  have k : 2 * (u/B^10) ≤ α*(u/B^4) := by
    growth [b.big,b.upos,hs,b.pitch,b.εpos,b.εle]
  have ep := pay yr b hx hx' (s := 1+α) (by constructor <;> linarith)
  have em := pay yr b hx hx' (s := 1-α) (by constructor <;> linarith)
  rw [abs_le] at e ep em
  constructor <;> linarith

end Sound.Right
end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
