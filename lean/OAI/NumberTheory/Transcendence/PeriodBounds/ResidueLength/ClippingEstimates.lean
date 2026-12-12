module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DiskClipping
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.TailBound
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResiduePreparation
import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.PolygonProof

-- share mesh interpolation via PolygonProof.
/-!
# Proof of supplements

The T calculation builds on Schanuel.ShiftedLattice.Metric and Tail.
(Mesh part: see credits at that section.)
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Visor

open OAI.NumberTheory.Transcendence.Schanuel CAT ShiftedLattice Circuit
open scoped unitInterval

universe u v

/-! ## T tail calculus -/

section

variable {X : Type u} [Lattice X] [Book X] [MetricSpace X] [Space X] [Priced X]
  {U b : ℝ}

attribute [local instance] clipTail

open MeasureTheory

omit [Space X] in
private lemma finite (h : 0 < U) (x y : X) (b : ℝ) :
    IntegrableOn (strike U x y) (Set.Ioi b) :=
  ((integrableOn_Ioi_comp_mul_left_iff (call x y) b h).mpr
   (integrable_call_Ioi ..)).integrable.div_const U

local notation "fee" => @tailNorm X _ inferInstance _

private lemma eqn (h : 0 < U) (hb : 0 ≤ b) (x y : X) :
    T U b x y = fee x y (U*b) ^ 2 / U / U / 2 := by
  rw [T, integral_add (finite h x y b) (finite h y x b),
    tail_fee_sq x y (mul_nonneg h.le hb), add_div, tail_sq_scaling _ _ _ h, tail_sq_scaling _ _ _ h]
  unfold strike
  rw [integral_div, integral_div]
  ring

private lemma path (v : ℕ → X) {s : ℝ} (hs : 0 ≤ s) (p : ℕ) :
    fee (v 0) (v p) (p*s) ≤ ∑ i ∈ Finset.range p, fee (v i) (v (i+1)) s := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Finset.sum_range_succ]
    exact (tailNorm_triangle _ (v p) _ (by positivity) hs).trans (add_le_add ih le_rfl)

private lemma chain (h : 0 < U) (p : ℕ) (v : ℕ → X) (hb : 0 ≤ b) :
    T U b (v 0) (v p) ≤ p * ∑ i ∈ Finset.range p, T U (b/p) (v i) (v (i+1)) := by
  have sm : 0 ≤ b/(p:ℝ) := by positivity
  have le : p * (U * (b/p)) ≤ U*b := by
    rcases p.eq_zero_or_pos with rfl|hp
    · simpa using mul_nonneg h.le hb
    · exact le_of_eq (by field_simp)
  simp only [eqn h hb, eqn h sm, ← Finset.sum_div, ← mul_div_assoc]
  gcongr
  exact (pow_le_pow_left₀ (tailNorm_nonneg ..)
    ((tailNorm_antitone _ _ le).trans (path v (by positivity) p)) 2).trans
    (by simpa [mul_div_assoc] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range p) (fun _ => (1:ℝ))
          (fun i => fee (v i) (v (i+1)) (U * (b/p))))

private theorem calculus (h : 0 < U) : Calculus X U where
  finite := finite h
  zero x y := by rw [eqn h le_rfl, mul_zero, tailNorm_zero]; ring
  chain p v _ := chain h p v
  geodesic x y z w _ hb t := by
    simp only [eqn h hb, ← mul_div_assoc, ← add_div]
    gcongr
    exact (pow_le_pow_left₀ (tailNorm_nonneg ..) (tFee_chord_le' ..) 2).trans
      ((convexOn_pow 2).2 (tailNorm_nonneg ..) (tailNorm_nonneg ..)
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))
  clipping x y b hb := by
    have pos : 0 ≤ b * U := by positivity
    refine ⟨?_, clip_strip _ _ pos, ?_⟩
    · have : IsModularLattice X := isModularLattice
      rw [sup_comm y _, sup_inf_assoc_of_le _ (shift_mono_right x (neg_le_self pos)),
        clip, sup_comm]
    rw [eqn h hb, mul_comm U b, tailNorm_comm, tail_fee _ _ pos]; ring
  continuous x b := by fun_prop

end

private theorem shiftExample : ShiftExample.{u,v} := by
  intro _ _ _ _ _ _ _ _ _ n hn _ o a x
  have t : 0 < √n := by positivity
  unfold x
  rw [LatticeAction.shift_pack, LatticeAction.pack_shift, shift_shift,
    dist_shift_self, dist_shift_self, ← two_mul, abs_mul, abs_mul, abs_of_pos t,
    Real.sqrt_mul (by norm_num)]
  constructor
  · rw [mul_div_cancel_right₀ _ t.ne']
  · norm_num
    field_simp
    rw [Real.sq_sqrt (by norm_num), abs_of_pos t]
    ring

/-! ## Mesh

Via Supply.PolygonProof, using PeriodBounds.ThetaGates.CircleInterpolation (including its private arc interpolation,
to avoid repeating the construction); the existence calculation
is adapted from there.
-/

open Filter

private lemma cases_turn {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ i : ℤ, ∃ t : I, z = turn ((i + t)/n) := by
  exact Supply.tile.spans hn z

variable {X : Type u} [MetricSpace X] [Space X]

private lemma mesh_exists {n : ℕ} (hn : 0 < n) (f : C(Circle, X)) :
    ∃! w, Mesh n f w := by
  obtain ⟨w,m⟩ : ∃ w, Mesh n f w := Supply.tile.exists_mesh hn f
  refine ⟨w,m,fun w' (m' : Mesh n f w') => ?_⟩
  ext z
  obtain ⟨i,t,rfl⟩ := cases_turn hn z
  rw [m', m]

variable [WSpace X]

private lemma approx (f : C(Circle, X)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, Mesh n f w → Close id f w ε := by
  filter_upwards [Supply.tile.approx f e] with n h
  intro w m z hz
  refine (dist_fill_le hz w f).trans ((ContinuousMap.dist_le e.le).mpr (fun b => ?_))
  rw [dist_comm]
  exact (h w m b).le

variable {J : Type v} {Y : J → Type u}
  [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)] [∀ j, WSpace (Y j)]
  {l : Filter J} {s : J → ℝ} {act : ∀ j, C(X, Y j)}

private lemma chords (pic : Picture l s act) {ε : ℝ} (e : 0 < ε)
    (K : Set X) (h : IsCompact K) :
    ∀ᶠ j in l, ∀ x ∈ K, ∀ y ∈ K, ∀ t : I, chord x y t ∈ K →
      dist (act j (chord x y t)) (chord (act j x) (act j y) t) ≤ ε * s j := by
  obtain ⟨δ,d,k⟩ := Metric.mem_uniformity_dist.mp
    (((h.prod h).image continuous_dist).uniformContinuousAt_of_continuousAt (· ^ 2)
      (by fun_prop) (Metric.dist_mem_uniformity (show 0 < ε^2/2 by positivity)))
  filter_upwards [pic.compact h d] with j hj
  intro x hx y hy t hz
  have pos := pic.pos j
  have sq (x) (hx : x ∈ K) (y) (hy : y ∈ K) :
      |dist x y ^ 2 * s j ^ 2 - dist (act j x) (act j y) ^ 2| ≤ (ε * s j)^2 / 2 := by
    have hδ : dist (dist x y) (dist (act j x) (act j y) / s j) < δ := by
      rw [dist_comm, Real.dist_eq]
      exact hj x hx y hy
    have q : dist (dist x y ^ 2) ((dist (act j x) (act j y) / s j)^2) < ε^2/2 :=
      k hδ ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rw [Real.dist_eq, div_pow, ← mul_div_cancel_right₀ (dist x y ^ 2) (pow_ne_zero 2 pos.ne'),
      ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos pos), div_lt_iff₀ (sq_pos_of_pos pos)] at q
    exact q.le.trans_eq (by ring)
  refine le_of_sq_le_sq ((cn ..).trans ?_) (by positivity)
  have xz := (abs_le.mp (sq _ hz x hx)).1
  have yz := (abs_le.mp (sq _ hz y hy)).1
  have xy := (abs_le.mp (sq x hx y hy)).2
  rw [dist_chord_left] at xz
  rw [dist_chord_right] at yz
  have ht := t.prop.1
  have ht' := sub_nonneg.mpr t.prop.2
  have gap : 0 ≤ 1 - (1 - (t:ℝ)) * t := by nlinarith
  linear_combination (1 - (t:ℝ)) * xz + (t:ℝ) * yz + (1 - (t:ℝ)) * (t:ℝ) * xy +
    ((ε * s j)^2 / 2) * gap

private lemma fixed (pic : Picture l s act)
    {n : ℕ} (hn : 0 < n) {v w : C(Circle, X)} (m : Mesh n v w)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ j in l, ∀ y, Mesh n ((act j).comp v) y → Close (act j) w y (ε * s j) := by
  filter_upwards [chords pic (half_pos e) _
    ((isCompact_range v.continuous).union (isCompact_range w.continuous)),
    pic.disk w (half_pos e)] with j hj disk
  intro y my z hz
  have pos := pic.pos j
  have bdy : dist y ((act j).comp w) ≤ ε/2 * s j := by
    refine (ContinuousMap.dist_le (by positivity)).mpr (fun u => ?_)
    obtain ⟨i,t,rfl⟩ := cases_turn hn u
    rw [my, ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, m, dist_comm]
    refine hj _ (Or.inl (Set.mem_range_self _)) _ (Or.inl (Set.mem_range_self _)) t ?_
    rw [← m]
    exact Or.inr (Set.mem_range_self _)
  exact ((dist_triangle ..).trans (add_le_add ((dist_fill_le hz ..).trans bdy)
    ((div_lt_iff₀ pos).mp (disk z hz)).le)).trans_eq (by ring)

private lemma fine (pic : Picture l s act)
    (v : C(Circle, X)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ j in l, ∀ y, Mesh n ((act j).comp v) y →
      Close (act j) v y (ε * s j) := by
  have e3 : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 0, approx v e3] with n hn ha
  obtain ⟨w,m,-⟩ := mesh_exists hn v
  have compact (u : C(Circle, X)) :=
    (isCompact_closedBall ..).image_of_continuousOn (continuousOn_fill u)
  filter_upwards [fixed pic hn m e3, pic.compact ((compact w).union (compact v)) e3]
    with j hj near
  intro y my z hz
  have one := hj y my z hz
  have two := (abs_lt.mp (near (fill w z) (Or.inl ⟨z,hz,rfl⟩)
    (fill v z) (Or.inr ⟨z,hz,rfl⟩))).2
  have last : dist (act j (fill w z)) (act j (fill v z)) ≤ (ε/3 + ε/3)*(s j) := by
    rw [← div_le_iff₀ (pic.pos j)]
    have hw : dist (fill w z) (fill v z) ≤ ε/3 := ha w m z hz
    linear_combination two.le + hw
  exact ((dist_triangle ..).trans (add_le_add one last)).trans_eq (by ring)

private theorem mesh : DiskApproximation where
  exists_unique := mesh_exists
  approx := approx
  transfer pic v _ h :=
    ⟨fun _ hn _ m => fixed pic hn m h, fine pic v h⟩

-- Compare the opposite weave in PeriodBounds.Entropy.ShearTest.
private theorem dilute [Arena.Facts] : Dilution := by
  intro _ A R _ _ x l u hx
  have close : dist x (A.anchor R l) ≤ dist (A.anchor R l) (A.anchor R u) := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [A.dist_anchor_sq]
    linear_combination hx.dist_lower + hx.dist_upper + sq_nonneg (dist x (A.anchor R u))
  refine ⟨?_, ?_, ?_, close, ?_, Tray.insert_rule, Tray.dilutes _ _ _⟩
  · apply Equiv.ext
    rintro ⟨a,b⟩
    change (-b,a) = (a-(b+a),(b+a)+(a-(b+a)))
    congr 1 <;> abel
  · rw [run_seq, run_swap, run_par, run_id, A.run_anchor]
  · refine (dist_triangle _ (A.anchor R l ⊠ A.anchor R l) _).trans ?_
    rw [dist_pack_left, dist_pack_right, dist_comm (A.anchor R l) x, two_mul]
    exact add_le_add close close
  · rw [dist_comm, A.dist_anchor, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.ordered)]

universe w
public theorem Result.of_prerequisites [Arena.Facts] : Result.{u,v,w} where
  tail := calculus
  shift := shiftExample
  mesh := Visor.mesh
  uniform := Visor.uniform calculus
  dilution := dilute
  compact := compactTail

end OAI.NumberTheory.Transcendence.PeriodBounds.Visor
