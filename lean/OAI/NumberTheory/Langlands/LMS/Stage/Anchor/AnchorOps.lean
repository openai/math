module

public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorLine
public import OAI.NumberTheory.Langlands.LMS.CenterReg
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Operations and parallel sets

Parallel points (and glide operations) survive gates,
products and specialization. Parallel products have parallel factors,
by additivity of J against anchors. Being parallel descends to a point
having no larger distances to the line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}

namespace Anchor

variable (a : S.Anchor K) (p : RefSite V)

theorem centered_orbit (A) (t) : (S.sys p).Centered (a.orbit p A t) :=
  ((S.sun p).centered_iff _).mpr (a.centered A t)

theorem centered_glide {x : S.sys p (a.reg.row A)} (hx : (S.sys p).Centered x) (t) :
    (S.sys p).Centered (a.glide p x t) :=
  a.glide_mem p ((S.sys p).isClosed_centered _) ((S.sys p).geoConvex_centered _)
    (a.centered_orbit p A) hx t

theorem orbit_prod (A B : Lab K) (t) :
    a.orbit p (A.prod B) t =
      (S.sys p).regMul a.reg (a.orbit p A t) (a.orbit p B t) := by
  rw [orbit, a.mul, (S.sun p).map_act, (S.sun p).map_mul]
  rfl

theorem rate_gate (e : Gate A B) : a.rate B = a.rate A := by
  rw [rate, ← a.act e, ← S.G.act_zero (a.reg.iso e), S.G.dist_act, rate]

theorem rate_prod [CenterAPI.{0}] (A B : Lab K) :
    a.rate (A.prod B) = a.rate A + a.rate B := by
  simp_rw [← a.orbit_speed .gen]
  rw [a.orbit_prod, a.orbit_prod .gen A B 0]
  exact S.G.dist_regMul_sq a.reg (a.centered A _) (a.centered A _)
    (a.centered B _) (a.centered B _)

variable [JTheory.{0}]

theorem J_gate (e : Gate A B) (t) (x : S.sys p (a.reg.row A)) :
    S.J p (a.D B t) ((S.sys p).act (a.reg.iso e) x) = S.J p (a.D A t) x := by
  rw [S.J_eq, S.J_eq, ← a.act e, (S.sun p).laws.J_act]

theorem J_prod (x : S.sys p (a.reg.row A)) (y : S.sys p (a.reg.row B)) (t) :
    S.J p (a.D (A.prod B) t) ((S.sys p).regMul a.reg x y) =
      S.J p (a.D A t) x + S.J p (a.D B t) y := by
  rw [S.J_eq, S.J_eq, S.J_eq, a.mul, regMul,
    (S.sun p).laws.J_act, (S.sun p).laws.J_mul,
    (a.centered _ _).rk_eq, (a.centered _ _).rk_eq,
    zero_mul, zero_mul, add_zero, add_zero]

theorem parallel_prod_iff (x : S.sys p (a.reg.row A)) (y : S.sys p (a.reg.row B)) :
    a.Parallel p (A := A.prod B) ((S.sys p).regMul a.reg x y) ↔
      a.Parallel p x ∧ a.Parallel p y := by
  rw [Parallel, Parallel, Parallel, a.J_prod, a.J_prod, add_add_add_comm]
  constructor
  · intro h; constructor <;> linarith [a.J_pair_nonpos p x, a.J_pair_nonpos p y]
  · rintro ⟨h, k⟩; rw [h, k, add_zero]

namespace Parallel

variable {a p}

theorem act {x : S.sys p (a.reg.row A)} (hx : a.Parallel p x) (e : Gate A B) :
    a.Parallel p ((S.sys p).act (a.reg.iso e) x) := by
  rw [Parallel, a.J_gate, a.J_gate]
  exact hx

theorem act_glide {x : S.sys p (a.reg.row A)} (hx : a.Parallel p x) (e : Gate A B) (t) :
    (S.sys p).act (a.reg.iso e) (a.glide p x t) =
      a.glide p ((S.sys p).act (a.reg.iso e) x) t := by
  apply (hx.act e).eq_glide ((hx.glide t).act e)
  · rw [lon, lon, a.J_gate, a.J_gate, a.rate_gate e]
    exact hx.lon_glide t
  · rw [(S.sys p).dist_act, a.dist_glide_sq, a.rate_gate e]

theorem prod {x : S.sys p (a.reg.row A)} {y : S.sys p (a.reg.row B)}
    (hx : a.Parallel p x) (hy : a.Parallel p y) :
    a.Parallel p (A := A.prod B) ((S.sys p).regMul a.reg x y) :=
  (a.parallel_prod_iff ..).mpr ⟨hx, hy⟩

theorem glide_prod [CenterAPI.{0}] {x : S.sys p (a.reg.row A)} {y : S.sys p (a.reg.row B)}
    (hx : a.Parallel p x) (hy : a.Parallel p y)
    (cx : (S.sys p).Centered x) (cy : (S.sys p).Centered y) (t) :
    a.glide p (A := A.prod B) ((S.sys p).regMul a.reg x y) t =
      (S.sys p).regMul a.reg (a.glide p x t) (a.glide p y t) := by
  apply Eq.symm
  apply (hx.prod hy).eq_glide ((hx.glide t).prod (hy.glide t))
  · rw [lon, lon, a.J_prod, a.J_prod, a.rate_prod, mul_add, add_add_add_comm
      (S.J _ _ x), ← lon, ← lon, ← lon, ← lon, hx.lon_glide, hy.lon_glide]
  · rw [(S.sys p).dist_regMul_sq a.reg (a.centered_glide _ cx _) cx
      (a.centered_glide _ cy _) cy,
      a.dist_glide_sq, a.dist_glide_sq, a.rate_prod, mul_add]

private theorem sunny {x : S.G (a.reg.row A)} (hx : a.Parallel .gen x) (p) :
    a.Parallel p (S.sun p x) ∧ a.lon p (S.sun p x) = a.lon .gen x := by
  have h (t) : S.J .gen (a.D A t) x ≤ S.J p (a.D A t) (S.sun p x) := by
    rw [S.J_gen, S.J_eq]; exact (S.sun p).laws.pairing_le ..
  unfold Parallel lon at *
  have hn := a.J_pair_nonpos p (S.sun p x)
  constructor <;> linarith [h 1, h (-1)]

theorem sun {x : S.G (a.reg.row A)} (hx : a.Parallel .gen x) (p) :
    a.Parallel p (S.sun p x) := (hx.sunny p).1

theorem lon_sun {x : S.G (a.reg.row A)} (hx : a.Parallel .gen x) (p) :
    a.lon p (S.sun p x) = a.lon .gen x := (hx.sunny p).2

theorem sun_glide {x : S.G (a.reg.row A)} (hx : a.Parallel .gen x) (p) (t) :
    S.sun p (a.glide .gen x t) = a.glide p (S.sun p x) t := by
  apply (hx.sun p).eq_glide ((hx.glide t).sun p)
  · rw [(hx.glide t).lon_sun, hx.lon_sun, hx.lon_glide]
  · rw [← a.dist_glide_sq .gen x t]
    exact pow_le_pow_left₀ dist_nonneg ((S.sun p).dist_le ..) _

open Filter in
theorem of_dist {x y : S.sys p (a.reg.row A)} (hx : a.Parallel p x)
    (hd : ∀ t, dist (a.orbit p A t) y ≤ dist (a.orbit p A t) x) : a.Parallel p y := by
  apply le_antisymm (a.J_pair_nonpos p y)
  have h (t) : S.J p (a.D A t) x ≤ S.J p (a.D A t) y := by
    rw [S.J_eq, S.J_eq]
    apply le_of_tendsto_of_tendsto ((S.sun p).laws.J_seq ..) ((S.sun p).laws.J_seq ..)
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [a.dilate_D _ _ hr]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ dist_nonneg (hd _) _) _) (by positivity)
  exact le_trans (ge_of_eq hx) (add_le_add (h _) (h _))

end Parallel

omit [JTheory.{0}] in
private theorem control' (e : Gate (A.prod B) (A.prod B))
    (he : ∀ a b, (e (a,b)).1 = a) {t : ℝ} (ht : 0 ≤ t) :
    let x := (S.sys p).regMul a.reg (a.orbit p A t) (a.orbit p B 0)
    (S.sys p).act (a.reg.iso e) x = x := by
  dsimp only [orbit, regMul]
  rw [← (S.sun p).map_mul, ← (S.sun p).map_act, ← (S.sun p).map_act, a.zero]
  exact congrArg (fun x => S.sun p x) (a.control e he t ht)

theorem control_orbit [CenterAPI.{0}] (e : Gate (A.prod B) (A.prod B))
    (he : ∀ a b, (e (a,b)).1 = a) (s t : ℝ) (ht : t ≤ s) :
    (S.sys p).act (a.reg.iso e) ((S.sys p).regMul a.reg (a.orbit p A s) (a.orbit p B t)) =
      (S.sys p).regMul a.reg (a.orbit p A s) (a.orbit p B t) := by
  have x := a.parallel_orbit p A (s-t)
  have y := a.parallel_orbit p B 0
  have h := x.glide_prod y (a.centered_orbit ..) (a.centered_orbit ..) t
  rw [a.glide_orbit, a.glide_orbit, sub_add_cancel, zero_add] at h
  rw [← h, (x.prod y).act_glide, a.control' p e he (sub_nonneg.mpr ht)]

end Anchor
end OAI.NumberTheory.Langlands.LMS.Stage
