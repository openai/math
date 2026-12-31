module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
import OAI.NumberTheory.Langlands.JointTensor
import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Ray activation: connecting short split to long quote

Use `Slit` at dense probes to start along the mixed chord, up to
sublinear error along a sequence. Exercise the row bounds on those
short splits. The joint Busemann lower bound then propagates along
the entire chord by convexity; continuity removes the probe
genericity. Apply `Steam` at the probe and at zero, differencing
energy estimates. Auxiliary terms cancel, so no error dependence
on auxiliary energy remains.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

open Langlands

open Langlands.Lab Langlands.EN Compression _root_.Filter Topology

set_option autoImplicit false

/-- Convexity propagates the lower support from short splits. -/
private lemma onset {Z : Type} [MetricSpace Z] [Zero Z] [CAT0 Z]
    (η : Tits Z) (y X : Z) (L : ℝ)
    (start : ∀ a ∈ Set.Ioc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ s ∈ Set.Ioc (0:ℝ) a, ∃ z : Z,
        dist (interp y X s) z ≤ ε*s ∧
        (1-s)*η.busemann 0 y + s*L ≤ η.busemann 0 z)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*η.busemann 0 y + t*L ≤ η.busemann 0 (interp y X t) := by
  rcases ht.1.eq_or_lt with rfl | h
  · simp
  have lim : Tendsto (fun ε : ℝ => η.busemann 0 (interp y X t) + ε*t*dist η 0)
      (𝓝[>] 0) (𝓝 (η.busemann 0 (interp y X t))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const t |>.mul_const (dist η 0)
      |>.const_add (η.busemann 0 (interp y X t))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨s, hs, z, close, hz⟩ := start t ⟨h, ht.2⟩ ε hε
  have err : η.busemann 0 z - η.busemann 0 (interp y X s) ≤ ε*s*dist η 0 := by
    rw [Tits.busemann_sub]
    exact (le_abs_self _).trans ((η.abs_busemann _ _).trans
      (mul_le_mul_of_nonneg_right close dist_nonneg))
  obtain ⟨r, hr, hr', rfl⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ s = r*t :=
    ⟨s/t, div_pos hs.1 h, (div_le_one h).2 hs.2, (div_mul_cancel₀ _ h.ne').symm⟩
  have cv := η.busemann_interp_le 0 y (interp y X t) hr.le hr'
  rw [interp_interp_left _ _ ht.1 ht.2 hr.le hr'] at cv
  apply (mul_le_mul_iff_right₀ hr).mp
  linear_combination hz + err + cv

private lemma lower_row {H : Geo finiteKit} {A N M : Lab finiteKit}
    {s T B : ℝ} {Y : State H ((A.prod N).prod M)}
    (hY : deficit (s*T) Y ≤ s*T * B) (h : ℝ) :
    let η := joint H A N M
    (1-s)*η.busemann 0 (anchor H _ h) + s*(T * rate H N - T * B)
      ≤ η.busemann 0 (warm Y ((1-s)*h)) := by
  dsimp only
  rw [← zero_warm, busemann_warm, busemann_warm, Tits.busemann_self]
  unfold deficit at hY
  linear_combination hY

section
variable {I : Type} [Fintype I] {H : Geo finiteKit}

private lemma lower_split {a n m : I → Lab finiteKit} {A N M : Lab finiteKit}
    (pa : Parts A a) (pn : Parts N n) (pm : Parts M m) {s T : ℝ} {B : I → ℝ}
    {Y : ∀ i, State H (((a i).prod (n i)).prod (m i))}
    (hY : ∀ i, deficit (s*T) (Y i) ≤ s*T * B i) (h : I → ℝ) :
    let p := (pa.prod pn).prod pm
    let η := joint H A N M
    (1-s)*η.busemann 0 (sensor H p h) + s*(T * rate H N - T * ∑ i, B i) ≤
      η.busemann 0 (tensPi p fun i => warm (Y i) ((1-s)*h i)) := by
  dsimp only [sensor]
  have dir := joint_pi pa pn pm H
  rw [dir.busemann, dir.busemann, rate_parts H pn, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => lower_row (hY i) (h i)

section sensors
variable {A N : Lab finiteKit} {a n : I → Lab finiteKit}

private lemma sensor_cont (p : Parts A a) :
    Continuous (sensor H p) := by
  refine continuous_iff_continuousAt.2 fun h => tendsto_tensPi p ?_
  exact fun i => ((continuous_apply i).anchor _ _).continuousAt

private lemma sensor_zero (p : Parts A a) :
    sensor H p 0 = 0 := by
  change tensPi p (fun i => anchor H (a i) 0) = _
  rw [tensPi_anchor, anchor_zero]

private lemma sensor_prod (pa : Parts A a) (pn : Parts N n) (h : I → ℝ) :
    sensor H (pa.prod pn) h = sensor H pa h ⊗ₑ sensor H pn h := by
  unfold sensor
  rw [← tensPi_prod]
  exact congrArg _ (funext fun i => anchor_prod ..)

private lemma aux_pair (pa : Parts A a) (pn : Parts N n) (h : I → ℝ) (T : ℝ) :
    pairing (sensor H pa h ⊗ₑ sensor H pn h)
      ((0 : State H A) ⊗ₑ anchor H N T) = ∑ i, h i * (T * rate H (n i)) := by
  rw [pairing_tens, pairing_zero, zero_add, pairing_anchor]
  unfold sensor
  rw [lon_tensPi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lon_anchor, mul_left_comm]

end sensors

variable {a n : I → ALab finiteKit}
  {A N : ALab finiteKit} {pa : Parts A.lab (labels a)} {pn : Parts N.lab (labels n)}
  {D : I → ALab finiteKit} {M : I → Lab finiteKit}
  {w T : ℝ} {B ℓ : I → ℝ} {x : State H (ALab.fpi D).lab}
  {X : State H ((A.lab.prod N.lab).prod (.fpi M))}

private lemma chord (slit : Slit) (hg : Good H w) (hT : 0 < T)
    (hx : Caps (.fpi D) x 0 T) (ex : Emits (.fpi D) x x)
    (lay : Layout a n pa pn D M T B ℓ x X)
    (h : I → ℝ) (hh : h ∈ hBox I T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let η := joint H A.lab N.lab (.fpi M)
    let y := (sensor H pa h ⊗ₑ sensor H pn h) ⊗ₑ sensor H (.fpi M) h
    (1-t)*η.busemann 0 y + t*(T * rate H N.lab - T * ∑ i, B i) ≤
      η.busemann 0 (interp y X t) := by
  let η := joint H A.lab N.lab (.fpi M)
  let pm := Parts.fpi M
  let y := sensor H ((pa.prod pn).prod pm)
  let L := T * rate H N.lab - T * ∑ i, B i
  dsimp only
  rw [← sensor_prod pa pn, ← sensor_prod]
  have cont : Continuous (η.busemann 0) :=
    continuous_iff_continuousAt.2 fun _ =>
      tendsto_const_nhds.busemann tendsto_const_nhds tendsto_id
  have closed : IsClosed {g | (1-t)*η.busemann 0 (y g) + t*L ≤
      η.busemann 0 (interp (y g) X t)} := by
    have cy : Continuous y := sensor_cont _
    exact isClosed_le ((continuous_const.mul (cont.comp cy)).add continuous_const)
      (cont.comp (cy.interp continuous_const continuous_const))
  refine closure_minimal ?_ closed (slit hg hT hx ex hh)
  rintro g ⟨_, gen⟩
  refine onset η (y g) X L ?_ t ht
  obtain ⟨c, hc, short⟩ := lay.short
  intro b hb ε hε
  obtain ⟨s, hs, z, hz, close⟩ := gen (min b c)
    ⟨lt_min hb.1 hc.1, (min_le_left _ _).trans hb.2⟩ ε hε
  obtain ⟨hsb, hsc⟩ := le_min_iff.mp hs.2
  obtain ⟨Y, hY, eq⟩ := short s ⟨hs.1, hsc⟩ z hz
  exact ⟨s, ⟨hs.1, hsb⟩, _, (eq g).trans_le close, lower_split pa pn pm hY g⟩

/-- Difference steam estimates at a probe and zero. -/
private lemma cancel {U V : Lab finiteKit}
    (R : State H (U.prod V)) (z m : State H V) (aux fin : State H U) (r : ℝ) (hr : 0 ≤ r)
    (atProbe : |dist m z ^ 2 - (dist (aux ⊗ₑ m) R ^ 2 - dist aux fin ^ 2)| ≤
      10000 * r * (dist m z + r))
    (atZero : |dist 0 z ^ 2 - (dist 0 R ^ 2 - dist 0 fin ^ 2)| ≤
      10000 * r * (dist 0 z + r)) :
    |pairing z m - pairing R (aux ⊗ₑ m) + pairing aux fin| ≤
      100000 * r * (dist z 0 + dist m 0 + r) := by
  rw [dist_comm 0 z, dist_comm 0 R, dist_comm 0 fin] at atZero
  let u := dist z 0 ^ 2 - (dist R 0 ^ 2 - dist fin 0 ^ 2)
  let v := dist m z ^ 2 - (dist (aux ⊗ₑ m) R ^ 2 - dist aux fin ^ 2)
  let budget := 100000 * r * (dist z 0 + dist m 0 + r)
  have K : 10000 * r ≤ 100000 * r := by gcongr; norm_num
  have bu : |u| ≤ budget := atZero.trans (mul_le_mul K
    (by gcongr; exact le_add_of_nonneg_right dist_nonneg) (by positivity) (by positivity))
  have d : dist m z ≤ dist z 0 + dist m 0 := by
    rw [dist_comm m z, dist_comm m 0]
    exact dist_triangle ..
  have bv : |v| ≤ budget := atProbe.trans (mul_le_mul K
    (by gcongr) (by positivity) (by positivity))
  have id : pairing z m - pairing R (aux ⊗ₑ m) + pairing aux fin = (u - v) / 2 := by
    rw [pairing_comm z, pairing_comm R]
    unfold pairing u v
    rw [dist_tens_zero_sq]
    ring
  rw [id, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num),
    mul_two]
  exact (abs_sub _ _).trans (add_le_add bu bv)

end

public theorem seam (slit : Slit) (steam : Steam) : Seam := by
  intro I _ a n A N pa pn D M H w T B ℓ x X hg hT hB hx ex lay
  unfold Quote
  dsimp only
  intro h hh
  have b := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hB i)
  have both (g : I → ℝ) (hbox : g ∈ hBox I T) :=
    steam pa pn hg hT b hbox lay.pa_add lay.pn_add lay.ready (chord slit hg hT hx ex lay g hbox)
  have zero := both 0 (fun _ => ⟨le_rfl, hT.le⟩)
  simp only [sensor_zero, zero_tens_zero] at zero
  have cancelled := cancel X (extract T X) _ _ _ _ (Real.sqrt_nonneg _) (both h hh) zero
  have pair := lay.pair h
  rw [sensor_prod, sensor_prod] at pair
  simp only [mul_add, Finset.sum_add_distrib] at pair
  rw [pair, aux_pair] at cancelled
  convert cancelled using 2
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
