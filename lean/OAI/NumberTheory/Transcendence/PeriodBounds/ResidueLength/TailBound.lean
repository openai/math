module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DiskClipping
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Fast
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Truncation
import OAI.NumberTheory.Transcendence.Schanuel.CAT.TailLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Transfer

/-!
# Proof of the tail bound

Uses Schanuel.Growth Cap and Record; adapts also the signed swap
calculation there. The signed swap works already on centered
realizations; the two free-shear tests up to vanishing distance hold
uniformly, via compactness. No exponent loss: a budget at scale
2·20 times anchor distance, plus vanishing error in macro units.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Visor

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit ShiftedLattice Filter
open scoped Alphabet

attribute [local instance] clipTail

section

-- Like Schanuel.Circuit.CoreTail (coreFee, massFee); for Dome.
section
variable {R : Type*} [GateSystem R] {V : R → Type*}
    [Wires V] [∀ A, MetricSpace (V A)] [Anchor V] [IsometricGates V] [∀ A, Space (V A)]
    [∀ A, Lattice (V A)] [∀ A, Book (V A)] [∀ A, Priced (V A)]

@[implicit_reducible]
private def domeFee {A : R} : Tail (CoreState V A) :=
  .ofIsometry CoreState.val CoreState.isometry_val

attribute [local instance] domeFee

private lemma domeMass [LatticeAction V] : MassTail (CoreState V) := by
  have := clipMassTail V
  exact {
    tailNorm_run g x y s := tailNorm_run g x.val y.val s
    tailNorm_pack_right x y z s := tailNorm_pack_right x.val y.val z.val s
  }

end

attribute [local instance] domeFee

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
  {C : PriceSystem ι} {S : Mask (Safe C.mood)}

private lemma put {A : Safe C.mood} {x y : Hall C A} {B ε : ℝ} (h : Rapid x y B ε) :
    Rapid (AuxiliaryCompletion.put S x) (AuxiliaryCompletion.put S y) B ε := by
  refine h.compare fun s hs => ?_
  rw [tail_fee _ _ hs, tail_fee _ _ hs]
  simp [clip, ← AuxiliaryCompletion.put_shift, ← AuxiliaryCompletion.put_inf, ← AuxiliaryCompletion.put_sup]

private lemma rapid_ghz [Fact (FlagTests.FlagTemplateLaws C)] {A : Safe C.mood} (hw : A.Warm)
    (b t t' : ℝ) :
    Rapid (Dome.ghz C S A b t) (Dome.ghz C S A b t')
      (20 * dist (Dome.ghz C S A b t) (Dome.ghz C S A b t')) 0 := by
  rw [← CoreState.dist_val, Dome.val_ghz, Dome.val_ghz, AuxiliaryCompletion.dist_put]
  exact Rapid.compare (put (S := S) (C.jarLeague.rapid_ghz hw b t b t')) fun _ _ => le_rfl

end

attribute [local instance] domeFee domeMass

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {A : Arena} [A.Fold] (p : F.SynchronizedShift A) {X : Type} [Alphabet X]

private lemma size {D H : ℝ} (d : 0 ≤ D) (h : 0 ≤ H)
    (w : width X ≤ D * Real.log F.k) (n : ℕ) :
    dist (F.sheet n X H) (F.sheet n X 0) ≤ H * √D * uMac F.k n := by
  have uk : 0 ≤ uMac F.k n := by
    have := F.k_pos
    unfold uMac signal
    positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ThermalInput.sheet, ThermalInput.sheet, F.dist_flask_sq n X h le_rfl, mul_pow (H * √D), uMac_sq F.k_one,
    mul_pow H, Real.sq_sqrt d]
  rw [F.unit_sq]
  linear_combination ((2:ℝ)^n * F.k^2 / 2) * H^2 * w

variable [AddCommGroup X]

private def g (F : ThermalInput) (n : ℕ) (X : Type) [Alphabet X] [AddCommGroup X] :
    F.page n X ◇ F.page n X ⇝ F.page n X ◇ F.page n X :=
  F.zipG n X X ⨟ F.mapG n (shear id) ⨟ invG (F.zipG n X X)

open AdmissibleGate.PermTrace in
omit [OriginalSpaceLaws] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] in
private lemma sweep (n : ℕ) :
    g F n X ⨟ swapG ⨟ invG (g F n X) ⨟ invG swapG ⨟ g F n X =
      swapG ⨟ idG ⨷ F.mapG n (Equiv.neg X) := by
  simp only [g, ThermalInput.zipG, ThermalInput.mapG, perm_swapG, perm_idG, perm_invG, perm_seq, perm_par]
  refine perm_ext fun i xy => Prod.ext (rowReg_ext _ _ _ _ _ ?_) (rowReg_ext _ _ _ _ _ ?_)
  · intro j
    change xy.1 j + (xy.2 j - xy.1 j) = xy.2 j
    abel
  · intro j
    change xy.2 j - xy.1 j - (xy.1 j + (xy.2 j - xy.1 j)) = - xy.1 j
    abel

private def tap {n : ℕ} (x y : Dome F.C F.Bin (F.page n X)) : ℝ :=
  dist (run (g F n X) (x ⊠ y)) (x ⊠ y)

omit [Fact (FlagTests.FlagTemplateLaws F.C)] in
private lemma nest {n : ℕ} (hi x lo : Dome F.C F.Bin (F.page n X))
    {B : ℝ} (h : Rapid hi lo B 0) :
    Rapid x lo (2 * B) (tap hi x + 2 * tap x lo) where
  nonneg := mul_nonneg (by norm_num) h.nonneg
  error_nonneg := by unfold tap; positivity
  bound t ht := by
    rw [mul_left_comm t]
    have swap : ∃ z, run (g F n X ⨟ swapG ⨟ invG (g F n X) ⨟ invG swapG ⨟ g F n X)
          (x ⊠ lo) = lo ⊠ z := by
      rw [sweep, run_seq, run_swap, run_par, run_id]
      exact ⟨_,rfl⟩
    refine (tailNorm_nested_lower _ hi x lo swap (mul_nonneg ht h.nonneg)).trans ?_
    rw [mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using h.bound t ht) (by norm_num)) le_rfl

open scoped Topology

private lemma dust
    {x y : p.G X}
    {xs ys : ∀ c : Window p, Dome F.C F.Bin (F.page c.n X)}
    (fixed : run (shear id) (x ⊠ y) = x ⊠ y)
    (hx : p.season.Plays x xs) (hy : p.season.Plays y ys) :
    Tendsto (fun c => tap (xs c) (ys c) / F.unit c.n) p.season.L (𝓝 0) := by
  have txy := p.promises.prod hx hy
  have h := p.promises.dist_lim (p.promises.gate (shear id) txy) txy
  rw [fixed, dist_self] at h
  refine h.congr (fun c => ?_)
  unfold tap g
  rw [run_seq, run_seq, ← dist_run (F.zipG c.n X X)
    (run (invG _) _), run_inv']

private lemma pointwise (x : p.G X)
    {D H : ℝ} (d : 0 ≤ D) (h : 0 ≤ H) (w : width X ≤ D * Real.log F.k)
    (hx : p.G.ShearControl x 0 H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in p.season.L,
      Rapid (c.act x) (F.sheet c.n X 0) (40*H*√D * uMac F.k c.n) (δ * F.unit c.n) := by
  have lo := dust p hx.1 (p.season.plays_act x) (p.promises.tile X le_rfl)
  have hi := dust p hx.2 (p.promises.tile X h) (p.season.plays_act x)
  have both := hi.add (lo.const_mul 2)
  rw [mul_zero, add_zero] at both
  filter_upwards [both.eventually (ge_mem_nhds hδ)] with c hc
  simp only [← mul_div_assoc, ← add_div] at hc
  have Hghz : Rapid (F.sheet c.n X H) (F.sheet c.n X 0)
      (20 * dist (F.sheet c.n X H) (F.sheet c.n X 0)) 0 :=
    rapid_ghz (F.warm_page c.n X) _ _ _
  refine (nest _ (c.act x) _ Hghz).mono ?_ ((div_le_iff₀ (F.unit_pos _)).mp hc)
  linear_combination 40 * size d h w c.n

private lemma compact (s : Set (p.G X)) (ks : IsCompact s)
    {D H : ℝ} (d : 0 ≤ D) (h : 0 ≤ H) (w : width X ≤ D * Real.log F.k)
    (hs : ∀ x ∈ s, p.G.ShearControl x 0 H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in p.season.L, ∀ x ∈ s,
      Rapid (c.act x) (F.sheet c.n X 0) (40*H*√D * uMac F.k c.n) (δ * F.unit c.n) := by
  have h3 : 0 < δ/3 := by positivity
  obtain ⟨t, ht, fin, cover⟩ := ks.finite_cover_balls h3
  filter_upwards [(p.promises.picture X).compact ks h3,
    (eventually_all_finite fin).mpr (fun y hy => pointwise p y d h w (hs y (ht hy)) h3)]
    with c hc at_points
  intro x hx
  obtain ⟨y, hy, close⟩ := Set.mem_iUnion₂.mp (cover hx)
  refine (at_points y hy).perturb ?_
  rw [dist_self]
  have aux : dist (c.act x) (c.act y) / F.unit c.n ≤ 2 * (δ/3) := by
    have h' := (abs_lt.mp (hc x hx y (ht hy))).2
    have : dist x y < δ/3 := close
    linarith
  linear_combination (div_le_iff₀ (F.unit_pos _)).mp aux

omit [OriginalSpaceLaws] [Digit] in
public theorem compactTail : CompactTail := by
  intro _ _ F _ _ hk _ _ p X _ _ D H ε d h w s ks hs e
  have := Real.log_pos hk
  filter_upwards [compact p s ks d h w hs (show 0 < ε * √(Real.log F.k) by positivity)]
    with c hc
  intro x hx
  rw [show ε * uMac F.k c.n = ε * √(Real.log F.k) * F.unit c.n by
    unfold uMac signal ThermalInput.unit; ring]
  exact (hc x hx).compare fun _ _ => le_rfl

section Guarantee

omit [AddCommGroup X]

-- Compare Schanuel.Pairing.Transfer.
private lemma guarantee
    (v : C(Circle, p.G X)) {ε L : ℝ} (he : 0 < ε) (hl : 0 ≤ L)
    (hk : 1 < F.k) (c : Window p)
    (calcT : Calculus (Air F c.n X) (uMac F.k c.n))
    (fee : ∀ z, @tailNorm _ _ inferInstance _
      (view p c (v z)) (floorState _) (L * signal F.k c.n) ≤ ε/4 * uMac F.k c.n)
    (disk : Close c.act v (c.act.comp v) (ε/4 * uMac F.k c.n)) :
    Guarantee p v ε L c := by
  let u := uMac F.k c.n
  have hu : 0 < u := uMac_pos hk _
  let b := L * signal F.k c.n
  have hb : 0 ≤ b := mul_nonneg hl (signal_pos hk _).le
  let o : Air F c.n X := floorState _
  let a : C(Circle, Air F c.n X) :=
    ⟨fun z => view p c (v z),
      CoreState.isometry_val.continuous.comp (c.act.comp v).continuous⟩
  have ac : Close (view p c) v a (ε/4 * u) := by
    intro z hz
    rw [← CoreState.wMap_val.fill_map (c.act.comp v) a (fun _ => rfl) hz]
    exact disk z hz
  let neat (w) := Near p c v w (ε/4)
  have dist_wa (w) (h : neat w) : dist w a ≤ ε/4 * u :=
    (ContinuousMap.dist_le (by positivity)).mpr h
  have cost (w) (h : neat w) (z : Circle) :
      dist (w z) (clip (w z) o b) ≤ ε/2 * u := by
    rw [← tail_fee _ _ hb]
    exact ((tailNorm_triangle_left (w z) (a z) o b).trans
      (add_le_add (h z) (fee z))).trans_eq (by change ε/4*u + ε/4*u = _; ring)
  have clear (w) (h : neat w) :
      Protected (cut w o b) L ∧
      Close id w (cut w o b) (ε/2 * u) ∧
      Close (view p c) v (cut w o b) (ε * u) := by
    have xy : Close id w (cut w o b) (ε/2 * u) := by
      intro z hz
      rw [id_eq, dist_comm]
      exact (dist_fill_le hz _ _).trans ((ContinuousMap.dist_le (by positivity)).mpr (cost w h))
    refine ⟨fun z _ => Pairing.strip_fill (strip_cut w o hb) z, xy, fun z hz => ?_⟩
    exact ((dist_triangle4 _ (fill w z) (fill a z) _).trans
      (add_le_add (add_le_add (xy z hz) ((dist_fill_le hz w a).trans (dist_wa w h)))
        (ac z hz))).trans_eq (by ring)
  have ha : neat a := fun z => by change dist _ (a z) ≤ ε/4 * u; rw [dist_self]; positivity
  refine ⟨?_, fun w h => ⟨cut w o b, fun _ => rfl, clear w h⟩,
    ⟨_,(clear a ha).1,(clear a ha).2.2⟩⟩
  intro w h z
  have eqb : √2 * L * uMac F.k c.n = b := by
    unfold uMac b
    field_simp
  rw [← (calcT.clipping _ _ (show 0 ≤ √2 * L by positivity)).2.2, eqb]
  exact pow_le_pow_left₀ (div_nonneg dist_nonneg hu.le)
    ((div_le_iff₀ hu).mpr (cost w h z)) 2

end Guarantee

-- Temperature accounting and clipping budget.
private theorem receipt
    (cal : ∀ (n), Calculus (Air F n X) (uMac F.k n))
    {D H ε : ℝ} (d : 0 ≤ D) (h : 0 ≤ H) (e : 0 < ε)
    (hk : 1 < F.k) (w : width X ≤ D * Real.log F.k)
    {B L t : ℝ} (hb : B = 40 * H * √D) (ht : 0 ≤ t) (hl : t * B ≤ L)
    (tiny : B / (1 + t) ≤ ε/8)
    (v : C(Circle, p.G X)) (hv : ∀ z, p.G.ShearControl (v z) 0 H) :
    ∀ᶠ c in p.season.L, Guarantee p v ε L c := by
  have log_pos := Real.log_pos hk
  have Bnn : 0 ≤ B := by rw [hb]; positivity
  have Lnn := (mul_nonneg ht Bnn).trans hl
  have h8 : 0 < ε/8 * √(Real.log F.k) := by positivity
  have h4 : 0 < ε/4 * √(Real.log F.k) := by positivity
  filter_upwards [compact p (Set.range v) (isCompact_range v.continuous)
    d h w (Set.forall_mem_range.mpr hv) h8,
    (p.promises.picture X).disk v h4] with c hc disk
  have pos := uMac_pos hk c.n
  -- as in PeriodBounds.HodgeBounds.JointEstimates
  have mac (a : ℝ) : a * uMac F.k c.n = a * √(Real.log F.k) * F.unit c.n := by
    unfold uMac signal ThermalInput.unit; ring
  refine guarantee p v e Lnn hk c (cal c.n) ?_ ?_
  · intro z
    have le : t * (B * uMac F.k c.n) ≤ L * signal F.k c.n := by
      rw [← mul_assoc]
      have := div_le_self (signal_pos hk c.n).le (show (1:ℝ) ≤ √2 by norm_num)
      exact mul_le_mul hl this pos.le Lnn
    have hz := hc _ ⟨z,rfl⟩
    rw [← hb, ← mac] at hz
    refine (hz.strike t ht le).trans ?_
    rw [mul_div_right_comm]
    linear_combination (uMac F.k c.n) * tiny
  · rw [mac]
    exact fun z hz => ((div_lt_iff₀ (F.unit_pos _)).mp (disk z hz)).le

private lemma withRecord [Arena.Facts] {H ε L : ℝ}
    (h : ∀ v : C(Circle, p.G X), (∀ z, p.G.ShearControl (v z) 0 H) →
      ∀ᶠ c in p.season.L, Guarantee p v ε L c) :
    Limit p H ε L X where
  receipt := h
  record f hf := by
    -- Cf. the `Luster` proof for the general depth version.
    let v : C(Circle, p.G X) := ⟨_, (p.G.continuousOn_record H).comp_continuous f.continuous hf⟩
    have hv (z : Circle) : p.G.ShearControl (v z) 0 H :=
      ⟨p.G.record_lower le_rfl (hf z), p.G.record_upper (hf z)⟩
    have disk (z) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
        fill v z = p.G.record (fill f z) := by
      rcases disk_cases hz with hz | ⟨z,rfl⟩
      · rw [fill_eq hz, fill_eq hz]
        symm
        apply p.G.record_wCenter (T := H)
        · exact fun _ => hf _
        · exact fun _ => rfl
      · rw [fill_circle, fill_circle]; rfl
    refine ⟨⟨v,disk,hv⟩,?_⟩
    filter_upwards [h v hv] with c hc
    obtain ⟨y,hy,close⟩ := hc.any
    refine ⟨y,hy,fun z hz => ?_⟩
    rw [Function.comp_apply, ← disk z hz]
    exact close z hz

omit [OriginalSpaceLaws] [Digit] in
public theorem uniform [Arena.Facts]
    (cal : ∀ {Y : Type 1} [Lattice Y] [Book Y] [MetricSpace Y] [Space Y] [Priced Y]
      {U : ℝ}, 0 < U → Calculus Y U) : Uniform := by
  intro D H ε d h e
  let B := 40 * H * √D
  let t := B / (ε/8)
  have ht : 0 ≤ t := by unfold t B; positivity
  have tiny : B / (1 + t) ≤ ε/8 := by
    rw [div_le_iff₀ (by positivity), mul_add, show ε/8*t = B by
      exact mul_div_cancel₀ _ (by positivity)]
    linarith
  refine ⟨max (t*B) 1, le_max_right _ _, ?_⟩
  intro _ _ F _ _ hk _ _ p X _ _ w
  exact withRecord p (receipt p (fun _ => cal (uMac_pos hk _)) d h e hk w
    rfl ht (le_max_left ..) tiny)

end OAI.NumberTheory.Transcendence.PeriodBounds.Visor
