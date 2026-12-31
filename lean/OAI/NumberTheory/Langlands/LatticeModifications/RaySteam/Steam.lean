module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Tits.HeatRetention
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure
import OAI.NumberTheory.Langlands.EN.GradeEntropy
import OAI.NumberTheory.Langlands.EN.CapAlg
import Mathlib.Tactic.LinearCombination

/-!
# Net energy with an auxiliary probe

Prove the energy estimate in `Steam`. We apply the abstract heat
argument of `NetHeat`. For the two probe nonincrease properties:
one auxiliary register at a time, move its temperature according to
the sign (raise in catalysts, lower in noise); caps on the raw state
bound that Busemann by the nominal one, so comparing energy changes
gives the nonincrease.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

/-!
## Heating the net energy

Metric estimate behind `Steam`.
Given a probe p, compare distance squared to the raw state x and
a nominal state r: the difference is called net here. Our goal
is to recover that net energy by looking after heating at some
aligned points — where the distance will be cheap enough to square.

We assume a Busemann lower bound to first order along the chord p to x.
This forces the net not to drop much upon heating p. Two more data
will be *nonincrease* between specific pairs of probes (see `recover`).
Sandwiching will thus force near constancy. That gets us the bend bound
needed for heat retention and hence the comparison.
-/

namespace NetHeat

open _root_.Filter Set Topology

variable {X : Type*} [MetricSpace X]

def net (x r q : X) : ℝ := dist q x ^ 2 - dist q r ^ 2

variable [CAT0 X] (ξ : Tits X) (x r p : X) {t E : ℝ}

private lemma onset (ht : 0 < t)
    (chord : ∀ s ∈ Icc (0 : ℝ) 1, s * (ξ.busemann p r - E) ≤ ξ.busemann p (interp p x s)) :
    net x r p - 2 * t * E ≤ net x r (ξ.ray p t) := by
  have germ : Tendsto (fun s : ℝ => net x r p - 2 * t * E - s * dist p x ^ 2)
      (𝓝[>] 0) (𝓝 (net x r p - 2 * t * E)) := by
    have base : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (base.mul_const (dist p x ^ 2)).const_sub (net x r p - 2 * t * E)
  apply le_of_tendsto germ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have lower := (chord s ⟨hs.1.le, hs.2⟩).trans (ξ.busemann_le_Q p _ ht)
  unfold Tits.Q at lower
  rw [le_div_iff₀ (by positivity)] at lower
  have upper := dist_interp_sq_le p x (ξ.ray p t) hs.1.le hs.2
  rw [dist_comm p (ξ.ray ..), ξ.dist_ray_base _ ht.le, dist_comm x] at upper
  unfold net
  have sp := hs.1
  apply (mul_le_mul_iff_right₀ sp).mp
  linear_combination lower + upper + s * ξ.dist_ray_sq_le p r ht.le

private lemma sandwich {f : ℝ} (ht : 0 < t) (he : 0 ≤ E)
    (high : ξ.busemann r x ≤ 0) (low : -E ≤ ξ.busemann r x)
    (v : net x r (ξ.ray r t) ≤ f)
    (w : f - 4 * (t * E) ≤ net x r (ξ.ray r (2 * t))) :
    let d := dist (ξ.ray x (2 * t)) (ξ.ray r (2 * t))
    d ^ 2 ≤ f + 2 * (t * E) ∧ f - 4 * (t * E) ≤ (d + 2 * √(4 * (t * E))) ^ 2 := by
  have dbl : 0 ≤ 2 * t := by positivity
  have step : ξ.ray (ξ.ray r t) t = ξ.ray r (2 * t) := by
    rw [ξ.ray_ray _ ht.le ht.le, two_mul]
  have cost := ξ.busemann_sub r (ξ.ray r t) x
  rw [ξ.busemann_ray r ht.le] at cost
  unfold net at v w
  rw [ξ.dist_ray_base _ ht.le, dist_comm] at v
  rw [ξ.dist_ray_base _ dbl, dist_comm] at w
  constructor
  · have eng := ξ.dist_ray_ray_sq_le x (ξ.ray r t) dbl ht.le
    rw [step, ξ.busemann_comm x, ← cost] at eng
    linear_combination eng + v + 2 * t * low
  · have near := ξ.retention_of_nominal x (ξ.ray r t)
      ht.le (show t ≤ 2 * t by linarith) le_rfl le_rfl (by linarith)
      (show 0 ≤ 4 * (t * E) by positivity) (by
        rw [step, ← cost]
        linear_combination v + w + 2 * t * high)
    rw [step, ξ.busemann_comm x, ← cost] at near
    have master := ξ.dist_ray_sq_le (ξ.ray r t) x ht.le
    rw [step, ← cost, dist_comm _ x, dist_comm (ξ.ray r t)] at master
    linear_combination near + master + w + 4 * t * high

private lemma budget {d e y f : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hy : 0 ≤ y)
    (close : |d - y| ≤ 10 * √e)
    (upper : d ^ 2 ≤ f + 2 * e)
    (lower : f - 4 * e ≤ (d + 2 * √(4 * e)) ^ 2) :
    |y ^ 2 - f| ≤ 10000 * √e * (y + √e) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at lower
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)] at lower
  obtain ⟨l, u⟩ := abs_le.mp close
  apply abs_le.mpr
  constructor
  · linear_combination lower + (d + y + 18 * √e) * u +
      9972 * √e * hy + 9800 * (sq_nonneg (√e)) - 4 * Real.sq_sqrt he
  · linear_combination upper + (d + y) * l + 10 * √e * u +
      9980 * √e * hy + 9898 * (sq_nonneg (√e)) - 2 * Real.sq_sqrt he

/-- Net recovery from heat comparison. `y` is a distance approximating the
one after heating. Crucially, we charge for its size but need no size
bound on the probe `p` or the raw point `x`. -/
lemma recover {y : ℝ} (ht : 0 < t) (he : 0 ≤ E) (hy : 0 ≤ y)
    (high : ξ.busemann r x ≤ 0)
    (chord : ∀ s ∈ Icc (0 : ℝ) 1, s * (ξ.busemann p r - E) ≤ ξ.busemann p (interp p x s))
    (v : net x r (ξ.ray r t) ≤ net x r p)
    (w : net x r (ξ.ray p (2 * t)) ≤ net x r (ξ.ray r (2 * t)))
    (close : |dist (ξ.ray x (2 * t)) (ξ.ray r (2 * t)) - y| ≤ 10 * √(t * E)) :
    |y ^ 2 - net x r p| ≤ 10000 * √(t * E) * (y + √(t * E)) := by
  have low := chord 1 ⟨zero_le_one, le_rfl⟩
  rw [interp_one, ← ξ.busemann_add p r x] at low
  have late := onset ξ x r p (show 0 < 2 * t by positivity) chord
  obtain ⟨up, lo⟩ := sandwich ξ x r ht he high (by linarith only [low]) v (by
    linear_combination late + w)
  exact budget dist_nonneg (by positivity) hy close up lo

end NetHeat

/-! ## Comparing probes and applying net recovery -/

open Lab EN Compression NetHeat

variable {H : Geo finiteKit} {I : Type} [Fintype I] {A N : ALab finiteKit}
  {B : Lab finiteKit} {T : ℝ}

private lemma net_push {L : Lab finiteKit} (e : Gate L B) {x r p q : State H L}
    (h : net (push e x) (push e r) (push e p) ≤ net (push e x) (push e r) (push e q)) :
    net x r p ≤ net x r q := by simpa [net] using h

/-- One auxiliary register (first factor); `T` is its nominal
temperature and `s` the sign of movement. -/
private def Bound (A : ALab finiteKit) (x : State H (A.lab.prod B)) (T s : ℝ) :=
  (s = 1 ∧ T = 0 ∧ LowAll x 0) ∨
  (s = -1 ∧ High ((Shift.reg A).onFst B) x T)

namespace Bound

variable {x : State H (A.lab.prod B)} {s : ℝ}

private lemma focus (h : Bound A x T s) (C D : ALab finiteKit)
    (e : Gate A.lab (C.lab.prod D.lab))
    (add : ∀ u v : A, e (u + v) = @Add.add (C.prod D) _ (e u) (e v)) :
    Bound C (push ((e.prod (.refl B)).trans (.assoc ..)) x) T s := by
  rcases h with ⟨hs, hT, hl⟩ | ⟨hs, hu⟩
  · exact .inl ⟨hs, hT, hl.push _⟩
  · refine .inr ⟨hs, (high_push_iff ..).mpr ?_⟩
    refine hu.of_map _ ⟨fun c => e.symm (c, (0 : D)), trivial⟩ ?_
    rintro ⟨(a : A), b⟩ (c : C)
    suffices a + e.symm (c, (0 : D)) = e.symm (((e a).1 : C) + c, (e a).2) from Prod.ext this rfl
    apply e.injective
    rw [add, e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext rfl (add_zero ((e a).2 : D))

variable [Split H]

private lemma cap (h : Bound A x T s) :
    (tensDir (thermalDir H A.lab s) 0).busemann 0 x ≤ -(s * (T * rate H A.lab)) := by
  rcases h with ⟨rfl, rfl, hl⟩ | ⟨rfl, hu⟩
  · rw [← readDir_fst, zero_mul, one_mul, neg_zero]
    exact (hl A (Piece.fst ..).toMap).entropy_nonpos
  · rw [← coolDir_fst, neg_one_mul, neg_neg]
    exact High.coolDir_le (L := A) hu

private lemma single (h : Bound A x T s) (z y : State H B)
    {a b : ℝ} (step : 0 ≤ s * (b - a)) :
    net x (anchor H A.lab T ⊗ₑ z) (anchor H A.lab b ⊗ₑ y) ≤
      net x (anchor H A.lab T ⊗ₑ z) (anchor H A.lab a ⊗ₑ y) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ b = a + t * s := by
    refine ⟨_, step, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> ring
  have master := (tensDir (thermalDir H A.lab s) 0).dist_ray_sq_le
    (anchor H A.lab a ⊗ₑ y) x ht
  rw [tensDir_ray, thermalDir_ray _ _ _ ht, Tits.zero_ray,
    ← Tits.busemann_sub _ 0, busemann_tensDir, busemann_thermalDir, lon_anchor,
    Tits.zero_busemann, speed_tensDir, thermalDir_speed_sq, dist_self] at master
  unfold net
  rw [← warm_anchor, dist_tens_sq, dist_tens_sq, dist_warm_sq, lon_anchor, lon_anchor]
  linear_combination master + 2 * t * h.cap

variable {a : I → ALab finiteKit} {p : Parts A.lab (labels a)}

private lemma bank (h : Bound A x T s) (add : Parts.IsAdd A a p) (z y : State H B)
    {u v : I → ℝ} (step : ∀ i, 0 ≤ s * (v i - u i)) :
    net x (anchor H A.lab T ⊗ₑ z) (sensor H p v ⊗ₑ y) ≤
      net x (anchor H A.lab T ⊗ₑ z) (sensor H p u ⊗ₑ y) := by
  classical
  let w (S : Finset I) (i : I) := if i ∈ S then v i else u i
  rw [show v = w Finset.univ by ext; simp [w]]
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => rw [show w ∅ = u by ext; simp [w]]
  | @insert i S hi ih =>
    apply le_trans _ ih
    obtain ⟨D, q, e, g, _, ee⟩ := add.pivot i
    change Gate _ ((a i).lab.prod D.lab) at e
    have same : (fun j : PivotTail i => anchor H (a j).lab (w (insert i S) j)) =
        (fun j : PivotTail i => anchor H (a j).lab (w S j)) := by
      funext j; simp [w, j.property]
    apply net_push ((e.prod (.refl B)).trans (.assoc ..))
    simp only [sensor, push_trans, push_prod, push_refl, push_anchor, anchor_prod, g.tens,
      push_assoc]
    rw [same, ← push_trans]
    apply (h.focus (a i) D e ee).single
    simpa [w, hi] using step i

end Bound

variable {a n : I → ALab finiteKit} {pa : Parts A.lab (labels a)} {pn : Parts N.lab (labels n)}
    {x : State H ((A.lab.prod N.lab).prod B)} {m : State H B}

private lemma drift [Split H] (ha : Parts.IsAdd A a pa) (hn : Parts.IsAdd N n pn)
    (ready : Ready A N T x) (u v u' v' : I → ℝ) (up : u ≤ u') (down : v' ≤ v) :
    let f (c d : I → ℝ) := net x (separated A.lab N.lab T 0 m)
      ((sensor H pa c ⊗ₑ sensor H pn d) ⊗ₑ m)
    f u' v' ≤ f u v := by
  intro f
  apply le_trans (b := f u v')
  · have h : Bound A (push (.assoc ..) x) 0 1 := .inl ⟨rfl, rfl, ready.low.push _⟩
    apply net_push (.assoc ..)
    rw [separated, sub_zero, push_assoc, push_assoc, push_assoc]
    apply h.bank ha; simpa using (show ∀ i, u i ≤ u' i from up)
  · let e := (Gate.assoc A.lab N.lab B).trans (.swap12 ..)
    have h : Bound N (push e x) T (-1) := .inr ⟨rfl, ready.noise.push _ _ (fun _ _ => rfl)⟩
    apply net_push e
    simp only [e, push_trans, separated, sub_zero, push_assoc, push_swap12]
    rw [← push_trans]
    apply h.bank hn
    intro i; linarith [down i]

public theorem steam : Steam := by
  intro I _ a n A N pa pn M H w T b h m X η aux fin p e d g ht hb hh ha hn ready chord
  have := g.split
  let R := separated A.lab N.lab T 0 m
  have nominal : η.busemann 0 R = T * rate H N.lab := by
    unfold η R separated
    rw [joint_tens, HeatPlane.tens_dir, HeatPlane.temp_dir, HeatPlane.temp_dir,
      busemann_tensDir, busemann_tensDir, busemann_thermalDir, busemann_thermalDir, lon_anchor,
      lon_anchor, Tits.zero_busemann]
    ring
  have move (s : ℝ) (hs : 0 ≤ s) :
      η.ray R s = (sensor H pa (fun _ => s) ⊗ₑ sensor H pn (fun _ => T - s)) ⊗ₑ m := by
    simp [η, R, joint_ray_separated _ _ _ _ _ hs, sensor, tensPi_anchor]
    rfl
  rw [show dist p X ^ 2 - dist aux fin ^ 2 = net X R p by
        simp only [net, p, R, separated, fin, anchor_zero, sub_zero, dist_tens_tens_right],
      show e = T * (T * b) by unfold e; ring]
  have dbl : 0 ≤ 2 * T := by positivity
  apply recover (y := d) η X R p ht (by positivity) dist_nonneg
  · rw [← η.busemann_sub 0, nominal, sub_nonpos]
    exact sub_nonneg.mp ready.deficit_nonneg
  · intro s hs
    rw [← η.busemann_sub 0, ← η.busemann_sub 0 p (interp ..), nominal]
    linear_combination chord s hs
  · rw [move _ ht.le]
    exact drift ha hn ready h h _ _ (fun i => (hh i).2) (fun i => by simpa using (hh i).1)
  · rw [move _ dbl]
    unfold η p aux
    rw [joint_ray_tens _ _ _ dbl]
    simp only [sensor, warm_tensPi, warm_anchor]
    exact drift ha hn ready _ _ (fun i => h i + _) (fun i => h i + _)
      (fun i => by dsimp; linarith [(hh i).1]) (fun i => by dsimp; linarith [(hh i).2])
  · have budget : deficit T X ≤ T * b := by
      have h := chord 1 ⟨zero_le_one, le_rfl⟩
      rw [interp_one] at h
      unfold deficit
      unfold η at h
      linarith only [h]
    have price : dist (result T X (2 * T)) (η.ray R (2 * T)) = d := by
      unfold η R
      rw [joint_ray_separated _ _ _ _ _ dbl, zero_add, separated, result,
        dist_tens_tens_left, dist_comm]
    rw [← price]
    apply (abs_dist_sub_le ..).trans
    apply (ready.active.split (by linarith)).trans
    gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
