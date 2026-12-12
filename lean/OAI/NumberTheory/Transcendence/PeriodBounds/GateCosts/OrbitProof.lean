module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Orbit
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatchedCosts

/-!
# Modest orbits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

variable {F : ThermalInput} {n : ℕ}
  {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]
  {X Q : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

local notation "Cond" => X → ComplexGL Q
local notation "Target" => S (F.page n (X × Q))

section bounded

variable {B D d : ℝ}

lemma sd_block_box {g : Cond} (h : g ∈ GateNormBall B) :
    sd (pitch (block g)) ≤ B := by
  have b := (lt_add_one B).le.trans (Real.add_one_le_exp B)
  rw [sd_pitch_blocks]
  exact sd_le _ fun p => abs_pitch_le ((h _).1.trans b) ((h _).2.trans b) _

lemma GateNormBall.light {g : F.ι → Cond} (h : ∀ i, g i ∈ GateNormBall B) : Light (array n g) :=
  light_wind F n _ ⟨B,.of_forall fun i => sd_block_box (h i)⟩

private lemma pair_mul {a c : ℝ} (p : a ≤ B) (q : c ≤ D) (s : 0 ≤ a) (t : 0 ≤ c) :
    a*c ≤ B*D := mul_le_mul p q t (s.trans p)

omit [DecidableEq X] [Nonempty X] [Fintype X] [Nonempty Q]
variable {g h u : X → ComplexGL Q}

lemma GateNormBall.mul (p : g ∈ GateNormBall B) (q : h ∈ GateNormBall D) :
    g*h ∈ GateNormBall (B*D) := by
  intro x
  rw [Pi.mul_apply, Units.val_mul, mul_inv_rev, Units.val_mul]
  exact ⟨(norm_mul_le ..).trans (pair_mul (p x).1 (q x).1
      (norm_nonneg _) (norm_nonneg _)),
    (norm_mul_le ..).trans ((pair_mul (q x).2 (p x).2
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm ..))⟩

lemma GateNormBall.inv (p : g ∈ GateNormBall B) : g⁻¹ ∈ GateNormBall B := by
  intro x
  rw [Pi.inv_apply,inv_inv]
  exact (p x).symm

lemma Near.right (p : Near d g h) (q : u ∈ GateNormBall D) : Near (d*D) (g*u) (h*u) := by
  intro x
  rw [Pi.mul_apply,Pi.mul_apply,Units.val_mul,Units.val_mul,← sub_mul]
  exact (norm_mul_le ..).trans (pair_mul (p x) (q x).1
    (norm_nonneg _) (norm_nonneg _))

lemma Near.symm (p : Near d g h) : Near d h g := fun x => (norm_sub_rev ..).trans_le (p x)

lemma Near.turn (p : Near d g h) (q : g ∈ GateNormBall B) :
    Near (B*d) (g⁻¹*h) 1 := by
  intro x
  rw [Pi.mul_apply,Pi.inv_apply,Units.val_mul,Pi.one_apply,Units.val_one,
    ← Units.inv_mul (g x), ← mul_sub]
  exact (norm_mul_le ..).trans (pair_mul (q x).2 (p.symm x)
    (norm_nonneg _) (norm_nonneg _))

lemma Near.small [Nonempty Q] (p : Near d g 1) (x : X) : ‖(g x).val‖ ≤ Real.exp d := by
  have w := p x
  rw [Pi.one_apply, Units.val_one] at w
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add w norm_one.le).trans (Real.add_one_le_exp _))

end bounded

section compact

omit [DecidableEq X] [Nonempty X] [Nonempty Q] in
lemma box_of_compact {K : Set (Cond)} (hk : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ K ⊆ GateNormBall B := by
  have c : Continuous (fun g : Cond =>
      max ‖fun x => (g x).val‖ ‖fun x => ((g x)⁻¹).val‖) := by fun_prop
  obtain ⟨C,h⟩ := (hk.image c).bddAbove
  refine ⟨max 1 C,le_max_left ..,fun g hg x => ?_⟩
  have p := max_le_iff.mp ((h ⟨_,hg,rfl⟩).trans (le_max_right 1 C))
  exact ⟨(norm_le_pi_norm _ x).trans p.1,(norm_le_pi_norm _ x).trans p.2⟩

end compact

lemma array_mul (g h : F.ι → Cond) :
    array n (g*h) = array n g * array n h := by
  simp only [array, Pi.mul_apply, map_mul, ← Pi.mul_def]

lemma array_inv (g : F.ι → Cond) :
    array n g⁻¹ = (array n g)⁻¹ := by
  simp only [array, Pi.inv_apply, map_inv, ← Pi.inv_def]

omit [∀ X, MetricSpace (S X)] in
lemma travel_mul (g h : Cond) (a : Target) :
    travel (g*h) a = travel g (travel h a) := by
  rw [travel,map_mul,ride_mul,run_seq]

omit [∀ X, MetricSpace (S X)] in
lemma travel_one (a : Target) : travel (1 : Cond) a = a := by
  rw [travel,map_one,ride_one,run_id]

omit [∀ X, MetricSpace (S X)] in
lemma array_travel {g : F.ι → Cond} (f : BoundedSurj (array n g)) (h : Cond) (a : Target) :
    run (glide (array n g)) (travel h a) =
      run (glide (array n (fun i => g i * h))) a := by
  have k : BoundedSurj (array (F := F) n (fun _ => h)) := floats_wind ..
  rw [← Pi.mul_def,array_mul,glide_mul f k,run_seq]; rfl

namespace Modest

variable {A A' : Set (S (F.page n (X × Q)))} {r : ℝ}

lemma sub (m : Modest A r) (h : A' ⊆ A) : Modest A' r := by
  refine ⟨m.pos, fun b => ?_⟩
  obtain ⟨C,c,p⟩ := m.est b
  exact ⟨C,c,fun _ _ u v d s t _ k => p _ _ u v d s t _ (h k)⟩

lemma compact (m : Modest A r) {K : Set (Cond)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ K, ∀ h ∈ K, ∀ a ∈ A,
        dist (travel g a) (travel h a) ≤ C * ‖fun x => (g x).val - (h x).val‖ ^ r := by
  obtain ⟨_,b,h⟩ := box_of_compact hk
  obtain ⟨C,c,p⟩ := m.est b
  exact ⟨C,c,fun g hg j hh =>
    p _ _ (fun _ => h hg) (fun _ => h hh) _ (norm_nonneg _)
      (fun _ x => norm_le_pi_norm (fun x => (g x).val - (j x).val) x)⟩

lemma orbit (m : Modest A r) {K : Set (Cond)} (hk : IsCompact K) : Modest (orbit A K) r := by
  obtain ⟨D,t,h⟩ := box_of_compact hk
  have t0 := zero_le_one.trans t
  refine ⟨m.pos, fun b => ?_⟩
  obtain ⟨C,c,p⟩ := m.est (one_le_mul_of_one_le_of_one_le b t)
  refine ⟨C*D^r, by positivity, ?_⟩
  rintro u v hu hv d hd s _ ⟨a,ha,g,hg,rfl⟩
  rw [array_travel (GateNormBall.light hu).floats,array_travel (GateNormBall.light hv).floats,
    mul_assoc,mul_comm (D ^ r), ← Real.mul_rpow hd t0]
  exact p _ _ (fun i => GateNormBall.mul (hu i) (h hg)) (fun i => GateNormBall.mul (hv i) (h hg))
    _ (by positivity) (fun i => (s i).right (h hg)) a ha

lemma hull [IsometricGates S] [Space (S (F.page n (X × Q)))] [∀ X, WSpace (S X)] [PreservesInterpolation S]
    (m : Modest A r) : Modest (hull A) r := by
  refine ⟨m.pos, fun b => ?_⟩
  obtain ⟨C,c,p⟩ := m.est b
  refine ⟨C,c, fun g h hg hh d hd s a ha => ?_⟩
  simp_rw [← turnstile (GateNormBall.light hg).floats (GateNormBall.light hh).floats]
  refine (keeps_fare _ _).hull_subset (fun x hx => ?_) ha
  exact (turnstile (GateNormBall.light hg).floats (GateNormBall.light hh).floats x).trans_le
    (p _ _ hg hh d hd s x hx)

lemma strong (m : Modest A r) (g : Cond) :
    Strong (fun h : Cond => array n (fun _ => h)) Set.univ g A := by
  intro ε he
  obtain ⟨K,k,hk⟩ := exists_compact_mem_nhds g
  obtain ⟨B,b,h⟩ := box_of_compact k
  obtain ⟨C,c,p⟩ := m.est b
  have t : Tendsto (fun d : ℝ => C*d^r) (𝓝 0) (𝓝 0) := by
    have s : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa [Real.zero_rpow m.pos.ne'] using (s.rpow_const (.inr m.pos.le)).const_mul C
  have ex : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ C*d^r ≤ ε :=
    eventually_mem_nhdsWithin.and ((t.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds he))
  obtain ⟨d,hd,hε⟩ := ex.exists
  have ne : ∀ᶠ v in 𝓝 g, Near d v g :=
    eventually_all.mpr fun x =>
      (show Continuous (fun v : Cond => ‖(v x).val - (g x).val‖) by fun_prop).continuousAt.eventually
        (ge_mem_nhds (by simpa using (hd : 0 < d)))
  rw [nhdsWithin_univ]
  refine ⟨_, inter_mem hk ne, fun v hv => ?_⟩
  have l i := h (hv i).1
  rw [show probe _ v = array n v from rfl]
  exact ⟨(GateNormBall.light l).floats,fun _ ha =>
    (p _ _ l (fun _ => h (mem_of_mem_nhds hk)) d (le_of_lt hd)
      (fun i => (hv i).2) _ ha).trans hε⟩

variable [IsometricGates S]

lemma tendsto (m : Modest A r) {a : Target} (ha : a ∈ A)
    {ι : Type*} {l : Filter ι} {g : Cond} {v : ι → Cond} {u : ι → Target}
    (hv : Tendsto v l (𝓝 g)) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => travel (v i) (u i)) l (𝓝 (travel g a)) :=
  (m.strong g).limit ha (by rwa [nhdsWithin_univ]) hu

variable [Nice S] [∀ X, WSpace (S X)] [Measured S] [DiskSpace (S (F.page n (X × Q)))]

lemma wholo (m : Modest A r) {K : Set ℂ} {u : ℂ → Target} (hu : WHolo u K)
    (ha : Set.MapsTo u K A) {g : ℂ → Cond} (gc : ContinuousOn g K)
    (gh : ∀ x i j, AnalyticOnNhd ℂ (fun z => (g z x).val i j) (interior K)) :
    WHolo (fun z => travel (g z) (u z)) K := by
  apply GateCosts.wholo (g := fun z => array n (fun _ => g z)) hu
  · intro z hz
    refine ⟨_, isOpen_interior.mem_nhds hz, .of_forall fun i w hw =>
      Leakage.analyticAt_l2.mpr (fun p q => ?_)⟩
    change AnalyticAt ℂ (fun z => ∏ j, (block (g z)).val (p j) (q j)) w
    simp_rw [block_apply]
    rw [← Finset.prod_fn]
    apply Finset.analyticAt_prod
    intros
    split_ifs
    · exact gh _ _ _ w hw
    · exact analyticAt_const
  · exact fun z hz => ((m.strong _).comp
      (show Tendsto g (𝓝[K] z) _ by rw [nhdsWithin_univ]; exact gc z hz)).mono
      (Set.singleton_subset_iff.mpr (ha hz))

end Modest

/-- Raw sums for array powers. -/
def sheet (n : ℕ) (d : F.ι → X → Q → ℝ) : LogField (F.page n (X × Q)) :=
  fun i y => ∑ j, d i (y j).1 (y j).2

lemma sheet_power (d : F.ι → X → Q → ℝ) (z) :
    power (sheet n d) z = array n (fun i x => wave (fun q => z i * d i x q)) := by
  funext i
  rw [array, wind_apply, block_wave, spread_wave,power,bend]
  simp [sheet,Finset.mul_sum,Function.uncurry]

lemma sheet_one (d : F.ι → X → Q → ℝ) :
    power (sheet n d) 1 = array n (fun i x => wave (fun q => d i x q)) := by simp [sheet_power]

lemma uni_array {g : F.ι → Cond} (h : ∀ i x, Uni (g i x)) (i) :
    Uni (array n g i) :=
  uni_spread fun _ => .block (h i)

def history (g : Cond) (z : X × Q) := pitch (g z.1) z.2

lemma drift_array (e : F.b.t = F.b.step) (g : F.ι → Cond) (i) :
    drift (array n g) i = √(2 ^ n) * sd (history (g i)) := by
  rw [array,drift_wind_raw_step F n e,sd_pitch_blocks];rfl

namespace Tuned

variable {a : S (F.page n (X × Q))} (h : Tuned a)

include h

omit [∀ X, MetricSpace (S X)] in
lemma shield (d : F.ι → X → Q → ℝ) : Shields a (sheet n d) := by
  intro z hz
  rw [sheet_power]
  exact h _ fun _ _ => .wave (by intro; simp [hz])

variable [IsometricGates S] [Nice S] [Calibrated S] [∀ X, WSpace (S X)] [Measured S]

lemma match_array {g : F.ι → Cond} (l : Light (array n g)) :
    fare a (array n g) ≤ peak (array n g) ∧
      (BoundedFourthMoment (sheet n fun i x => pitch (g i x)) → fare a (array n g) = peak (array n g)) := by
  let u i x := stageLeft (g i x)
  let v i x := stageRight (g i x)
  have hu i x : Uni (u i x) := uni_stageLeft _
  have hv i x : Uni (v i x) := uni_stageRight _
  refine fare_matched (uni_array hu) (uni_array hv) ?_ l (h _ hu) (h _ hv) (h.shield _)
  rw [sheet_one,← array_mul,← array_mul]
  exact congrArg (array n) (funext fun i => funext fun x => svd _)

lemma fare (e : F.b.t = F.b.step) (g : Cond) :
    dist (travel g a) a = √(2 ^ n) * sd (history g) := by
  have l : Light (array (F := F) n fun _ => g) := light_wind F n _ ⟨_,.of_forall fun _ => le_rfl⟩
  refine ((h.match_array l).2 (layer_fourth F n e (history g))).trans ?_
  rw [array,peak_wind _ _ e,sd_pitch_blocks]; rfl

lemma limited (e : F.b.t = F.b.step) {B : ℝ} {g : F.ι → Cond}
    (p : ∀ i x q, |pitch (g i x) q| ≤ B) :
    GateCosts.fare a (array n g) ≤ √(2 ^ n) * B := by
  have d i : drift (array n g) i ≤ √(2 ^ n) * B := by
    rw [drift_array e]
    exact mul_le_mul_of_nonneg_left (sd_le _ fun _ => p i _ _) (by positivity)
  have l : Light (array n g) := ⟨_,.of_forall d⟩
  exact (h.match_array l).1.trans (le_of_tendsto' l.tendsto d)

lemma lip {B d : ℝ} (e : F.b.t = F.b.step) {g k : F.ι → Cond}
    (hg : ∀ i, g i ∈ GateNormBall B) (hk : ∀ i, k i ∈ GateNormBall B)
    (s : ∀ i, Near d (g i) (k i)) :
    dist (run (glide (array n g)) a) (run (glide (array n k)) a) ≤
      √(2 ^ n) * (B*d) := by
  rw [← turnstile (GateNormBall.light hg).floats (GateNormBall.light hk).floats, ← array_inv, ← array_mul]
  apply h.limited e
  intro i x
  apply abs_pitch_le (((s i).turn (hg i)).small x)
  rw [← Pi.inv_apply,mul_inv_rev, inv_inv]
  exact ((s i).symm.turn (hk i)).small x

omit h in
lemma modest (e : F.b.t = F.b.step) : Modest {a : Target | Tuned a} 1 := by
  refine ⟨one_pos, fun {B} b => ⟨√(2 ^ n) * B, by positivity, ?_⟩⟩
  intro g k hg hk d _ s a h
  rw [Real.rpow_one,mul_assoc]
  exact lip h e hg hk s

end Tuned

lemma Modest.from_local [IsometricGates S] [Nice S] [Calibrated S] [∀ X, WSpace (S X)] [Measured S]
    (e : F.b.t = F.b.step) {A : Set (Target)} {r R C D : ℝ} (r0 : 0 < r)
    (pos : 0 < R) (c : 0 ≤ C) (d : 0 ≤ D)
    (coarse : ∀ a ∈ A, ∃ b, Tuned b ∧ dist a b ≤ D)
    (fast : ∀ a ∈ A, ∀ s, 0 ≤ s → s ≤ R → ∀ g : F.ι → X → ComplexGL Q,
      (∀ i, Near s (g i) 1) → fare a (array n g) ≤ C*s^r) :
    Modest A r := by
  refine ⟨r0, fun {B} b => ?_⟩
  have b0 := zero_le_one.trans b
  let V := √(2 ^ n) * (B*B) + 2*D
  have v : 0 ≤ V := by unfold V;positivity
  let W := max C (V / R^r)
  have w : 0 ≤ W := c.trans (le_max_left ..)
  refine ⟨W*B^r, by positivity, ?_⟩
  intro g k hg hk s s0 ne a ha
  rw [← turnstile (GateNormBall.light hg).floats (GateNormBall.light hk).floats, ← array_inv, ← array_mul,
    mul_assoc, ← Real.mul_rpow b0 s0]
  rcases le_total (B*s) R with low|high
  · exact (fast a ha _ (by positivity) low _ (fun i => (ne i).turn (hg i))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · obtain ⟨x,hx,ad⟩ := coarse a ha
    refine le_trans (b := V) ((fare_le a x _).trans (add_le_add (hx.limited e ?_)
      (mul_le_mul_of_nonneg_left ad (by norm_num)))) ?_
    · intro i y
      have t := GateNormBall.mul (GateNormBall.inv (hg i)) (hk i) y
      have z := (lt_add_one (B*B)).le.trans (Real.add_one_le_exp _)
      exact abs_pitch_le (t.1.trans z) (t.2.trans z)
    · exact ((div_le_iff₀ (by positivity : 0 < R^r)).mp (le_max_right C (V / R^r))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pos.le high r0.le) w)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
