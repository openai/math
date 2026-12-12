module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Penalty
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.SymmetricSampling

/-!
# Invariant nets for recovery (*Arithmetic estimates* §C.9)

We can choose the centers by packing orbits, away from non-trivial
fixed points. Key: at such a point, displacement dominates distance
(by finite order). Thus centers have spacing ≳ h even within an orbit,
yet cover at scale O(h).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

section Displacement

/-- Finite order germ tangent to identity: the sum of iterates has invertible derivative. -/
theorem spin {f : ℂ → ℂ} (hz : f 0 = 0) (hd : HasStrictDerivAt f 1 0)
    {n : ℕ} (hp : 0 < n) (hn : f^[n] =ᶠ[𝓝 0] id) : f =ᶠ[𝓝 0] id := by
  let g := ∑ i ∈ Finset.range n, f^[i]
  have hg : HasStrictDerivAt g n 0 := by
    unfold g
    simpa using (HasStrictDerivAt.sum (u := Finset.range n) fun i _ => hd.iterate 0 hz i)
  obtain ⟨C, -, h⟩ := (HasDerivAtFilter.isTheta_sub hg (by exact_mod_cast hp.ne')).2.exists_pos
  have t : Tendsto (fun z => (f z, z)) (𝓝 0) (𝓝 (0, 0)) :=
    (hz ▸ hd.hasDerivAt.continuousAt.tendsto).prodMk_nhds tendsto_id
  filter_upwards [hn, t.eventually h.bound] with z hn hb
  change ‖f z - z‖ ≤ C * ‖g (f z) - g z‖ at hb
  have e : g (f z) - g z = 0 := by
    unfold g
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact (Finset.sum_range_sub (fun i => f^[i] z) n).trans (sub_eq_zero.mpr hn)
  simpa [e, sub_eq_zero] using hb

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]

/-- Displacement near a point, unless the action is trivial there. -/
theorem movement (ht : Tame S) (g : S ≃ₜ S) (hg : Hol g) {n : ℕ}
    (hp : 0 < n) (hn : g ^ n = 1) (x : S) :
    g =ᶠ[𝓝 x] id ∨ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, dist y x ≤ C * dist (g y) y := by
  by_cases hx : g x = x
  swap
  · have h : ∀ᶠ y in 𝓝 x, dist y x < 1 * dist (g y) y :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simpa using dist_pos.mpr hx)
    exact .inr ⟨1, zero_le_one, h.mono (fun _ h => h.le)⟩
  obtain ⟨t, zt, rfl⟩ := Tile.exists_center x
  let f := t.symm ∘ g ∘ t
  have mem := t.map_source zt
  have hz : f 0 = 0 := (congrArg t.symm hx).trans (t.left_inv zt)
  have moved : Tendsto (g ∘ t) (𝓝 0) (𝓝 (t 0)) :=
    (show 𝓝 (g (t 0)) = _ from congrArg _ hx) ▸
      (g.continuous.continuousAt.tendsto.comp (t.continuousAt zt))
  have sem : ∀ᶠ z in 𝓝 0, t (f z) = g (t z) :=
    moved.eventually (t.eventually_right_inverse mem)
  have diff : HasStrictDerivAt f (deriv f 0) 0 :=
    (t.analytic t zt (hg _) (by rwa [hx])).hasStrictDerivAt
  by_cases he : deriv f 0 = 1
  · left
    rw [he] at diff
    have tend : Tendsto f (𝓝 0) (𝓝 0) := by
      simpa only [hz] using diff.hasDerivAt.continuousAt.tendsto
    have eq (k : ℕ) : ∀ᶠ z in 𝓝 0, f^[k] z = t.symm ((g ^ k) (t z)) := by
      induction k with
      | zero =>
        rw [pow_zero]
        exact (t.eventually_left_inverse zt).mono (fun _ h => h.symm)
      | succ k ih =>
        rw [pow_succ]
        filter_upwards [tend.eventually ih, sem] with z hz h
        rw [Function.iterate_succ_apply, hz, h]; rfl
    have triv := spin hz diff hp (by
      have h := eq n
      rw [hn] at h
      filter_upwards [h, t.eventually_left_inverse zt] with z he hi using he.trans hi)
    rw [← t.map_nhds_eq zt]
    refine eventually_map.mpr ?_
    filter_upwards [triv, sem] with z hz h using h.symm.trans (congrArg t hz)
  · right
    obtain ⟨A, U, hu, hA⟩ := ht.src t zt
    obtain ⟨B, V, hv, hB⟩ := ht.tgt t mem
    obtain ⟨C, hc, h⟩ := (HasDerivAtFilter.isTheta_sub
      (diff.sub (hasStrictDerivAt_id _)) (sub_ne_zero.mpr he)).2.exists_pos
    have tend : Tendsto (fun z : ℂ => (z, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    refine ⟨A * (C * (B : ℝ)), by positivity, ?_⟩
    rw [← t.map_nhds_eq zt, eventually_map]
    filter_upwards [hu, t.continuousAt zt hv, moved hv, tend.eventually h.bound,
      t.eventually_left_inverse zt] with z zu zv gv hz' zl
    have bh := hB.dist_le_mul (g (t z)) gv (t z) zv
    rw [zl] at bh
    rw [mul_assoc, mul_assoc]
    exact (hA.dist_le_mul _ zu _ (mem_of_mem_nhds hu)).trans
      (mul_le_mul_of_nonneg_left
        ((show dist z 0 ≤ C * dist (f z) z by simpa [hz, dist_eq_norm] using hz').trans
          (mul_le_mul_of_nonneg_left bh hc.le)) A.coe_nonneg)

end Displacement

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
variable {H : Subgroup (S ≃ₜ S)}

/-- Suitable representative center: displacement at least h except for elements
trivial on an h-ball; far from a buffer finite set. -/
def OrbitCenter (H : Subgroup (S ≃ₜ S)) (E : Set S) (h : ℝ) (p : S) : Prop :=
  (∀ g : H, h ≤ dist (g.val p) p ∨ EqOn g.val id (closedBall p h)) ∧
  ∀ e ∈ E, h ≤ dist e p

omit [CompactSpace S] in
/-- Locally, staying away from x suffices. -/
theorem Crew.away (Hc : Crew H) (ht : Tame S) {E : Set S} (he : E.Finite) (x : S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall x r,
      ∀ h, C * h ≤ dist y x → OrbitCenter H E h y := by
  have : Finite H := Hc.fin.to_subtype
  have self {C h : ℝ} (hc : 1 ≤ C) {y} (hy : C * h ≤ dist y x) :
      h ≤ dist y x :=
    le_of_mul_le_mul_left (hy.trans (le_mul_of_one_le_left dist_nonneg hc)) (zero_lt_one.trans_le hc)
  have dis (g : H) : ∀ᶠ C : ℝ in atTop, ∀ᶠ y in 𝓝 x,
      ∀ h, C * h ≤ dist y x →
        h ≤ dist (g.val y) y ∨ EqOn g.val id (closedBall y h) := by
    rcases movement ht g.val (Hc.hol _ g.2) (orderOf_pos g)
      (congrArg Subtype.val (pow_orderOf_eq_one g)) x with near | far
    · obtain ⟨r, hr, eq⟩ := nhds_basis_closedBall.mem_iff.mp near
      filter_upwards [eventually_ge_atTop 1] with C hC
      filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy h hh
      rw [mem_closedBall] at hy
      exact .inr (fun _ hz => eq (closedBall_subset_closedBall'
        (by linarith only [self hC hh, hy]) hz))
    · obtain ⟨A, -, far⟩ := far
      filter_upwards [eventually_ge_atTop A, eventually_gt_atTop 0] with C hC hp
      filter_upwards [far] with y hy h hh
      exact .inl (le_of_mul_le_mul_left
        ((hh.trans hy).trans (mul_le_mul_of_nonneg_right hC dist_nonneg)) hp)
  have clear : ∀ᶠ y in 𝓝 x, ∀ e ∈ E, dist y x ≤ dist e y := by
    refine (eventually_all_finite he).mpr (fun e _ => ?_)
    by_cases hx : e = x
    · subst e; exact Eventually.of_forall fun _ => (dist_comm ..).le
    have : ∀ᶠ y in 𝓝 x, dist y x < dist e y :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hx)
    exact this.mono (fun _ h => h.le)
  obtain ⟨C, hC, ok⟩ := ((eventually_ge_atTop 1).and (eventually_all.mpr dis)).exists
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (clear.and (eventually_all.mpr ok))
  exact ⟨C, hC, r, hr, fun y hy a ha => ⟨fun g => (h hy).2 g a ha,
    fun e he => (self hC ha).trans ((h hy).1 e he)⟩⟩

/-- Suitable centers form a net: perturb each point using a disk if necessary. -/
theorem Crew.centers (Hc : Crew H) (ht : Tame S) {E : Set S} (he : E.Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ h in fine, ∀ y : S, ∃ p, OrbitCenter H E h p ∧ dist y p ≤ C * h := by
  suffices good : ∀ᶠ s in atTop.curry fine, ∀ y : S,
      ∃ p, OrbitCenter H E s.2 p ∧ dist y p ≤ s.1 * s.2 from
    ((eventually_ge_atTop 1).and (eventually_curry_iff.mp good)).exists
  apply gather_all
  intro x
  obtain ⟨K, hp, r, hr, good⟩ := Hc.away ht he x
  refine ⟨_, closedBall_mem_nhds x hr, eventually_curry_iff.mpr ?_⟩
  obtain ⟨t, src, tx, -⟩ := Tile.exists_disk (x := x) univ_mem (R := 2) (by norm_num)
  have conn : IsPreconnected t.source := by rw [src]; exact (convex_ball ..).isPreconnected
  have z : 0 ∈ t.source := by rw [src]; norm_num
  have w : 1 ∈ t.source := by rw [src]; norm_num [mem_ball]
  have d : 0 < dist (t 1) x := by
    rw [← tx]
    exact dist_pos.mpr (fun h => one_ne_zero (t.injOn w z h))
  have tend : Tendsto (fun h => K * h) fine (𝓝 0) := by simpa using fine_small.const_mul K
  dsimp only
  filter_upwards [eventually_ge_atTop (2 * K)] with C hc
  filter_upwards [fine_pos, tend.eventually (ge_mem_nhds d), tend.eventually (ge_mem_nhds hr)]
    with h hh hi hr' y hy
  rcases le_total (K * h) (dist y x) with hy' | hy'
  · exact ⟨y, good y hy h hy', by rw [dist_self]; exact mul_nonneg (by linarith only [hp, hc]) hh.le⟩
  have hp' : dist (t 0) x ≤ K * h := by rw [tx, dist_self]; exact dist_nonneg.trans hy'
  obtain ⟨u, -, e⟩ := conn.intermediate_value z w
    ((continuous_id.dist (continuous_const (y := x))).comp_continuousOn t.continuousOn) ⟨hp', hi⟩
  change dist (t u) x = K * h at e
  exact ⟨_, good (t u) (e.le.trans hr') h e.ge,
    (dist_triangle_right ..).trans ((add_le_add hy' e.le).trans (by
      rw [← add_mul]; gcongr; rwa [← two_mul]))⟩

/-- Pushing forward a tile by a crew element. -/
def pushBud (hc : Crew H) (g : H) (t : Tile S) : Tile S :=
  Tile.ofInjOn (g.val ∘ t) t.source t.open_source
    (fun _ hz _ hw e => t.injOn hz hw (g.val.injective e))
    (fun z hz => (hc.hol _ g.2 _).comp z (t.hol hz))

/-- Simultaneous scale bound for the crew. -/
def Reach (H : Subgroup (S ≃ₜ S)) (L : ℝ) : Prop :=
  ∀ (g : H) (x y : S), dist (g.val x) (g.val y) ≤ L * dist x y

theorem Crew.reach (hc : Crew H) (ht : Tame S) :
    ∃ L : ℝ, 1 ≤ L ∧ Reach H L := by
  have : Finite H := hc.fin.to_subtype
  refine ((eventually_ge_atTop 1).and (eventually_all.mpr (fun g : H => ?_))).exists
  have lip : Lip g.val := fun t => (ht (pushBud hc g t)).1
  obtain ⟨C, hC⟩ := ht.lip_iff.mp lip
  filter_upwards [eventually_ge_atTop (C : ℝ)] with L hl x y
  exact (hC.dist_le_mul ..).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)

variable {L h : ℝ}

omit [CompactSpace S] in
theorem pushBud_lens (hc : Crew H) (reach : Reach H L) (hl : 1 ≤ L) (g : H)
    {K r : ℝ} {t : Tile S} (l : Lens K h t r) :
    Lens (L * K) h (pushBud hc g t) r := by
  have hk := zero_lt_one.trans_le l.one_le
  have hl' := zero_lt_one.trans_le hl
  have hp := l.pos
  have k := le_mul_of_one_le_left hk.le hl
  refine ⟨l.one_le.trans k, hp, l.scale, l.source, fun s hs hs' x hx => ?_, fun s hs hs' => ?_⟩
  · have hr := reach g⁻¹ x (g.val (t 0))
    change dist (g.val.symm x) (g.val.symm _) ≤ _ at hr
    rw [g.val.symm_apply_apply] at hr
    have hi : dist (g.val.symm x) (t 0) ≤ s ^ K * h / K := by
      refine (hr.trans (mul_le_mul_of_nonneg_left hx hl'.le)).trans ?_
      field_simp
      exact rpow_down hs.le hs' hk.le k
    obtain ⟨z, hz, e⟩ := l.inner s hs hs' hi
    exact ⟨z, hz, (congrArg g.val e).trans (g.val.apply_symm_apply x)⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mul_assoc L K, mul_assoc L]
    refine (reach g (t z) (t 0)).trans (mul_le_mul_of_nonneg_left
      ((mem_closedBall.mp (l.outer s hs hs' ⟨z, hz, rfl⟩)).trans ?_) hl'.le)
    exact mul_le_mul_of_nonneg_left (rpow_down hs.le hs' (by positivity)
      (one_div_le_one_div_of_le hk k)) (by positivity)

/-- A garden of representative centers. -/
structure Garden (H : Subgroup (S ≃ₜ S)) (E : Set S) (A h : ℝ)
    {ι : Type} (p : ι → S) : Prop where
  same (i j : ι) (g k : H)
    (close : dist (g.val (p i)) (k.val (p j)) < h / A) :
    i = j ∧ EqOn g.val k.val (closedBall (p i) h)
  cover (x : S) : ∃ (i : ι) (g : H), dist x (g.val (p i)) ≤ A * h
  avoid (i : ι) (g : H) (x : S) (hx : x ∈ E) :
    h / A ≤ dist x (g.val (p i))

theorem Crew.garden (hc : Crew H) (ht : Tame S) {E : Set S} (he : E.Finite) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ h in fine, ∃ (ι : Type) (_ : Finite ι) (p : ι → S),
      ∀ A : ℝ, B ≤ A → Garden H E A h p := by
  obtain ⟨L, hl, reach⟩ := hc.reach ht
  have : Finite H := hc.fin.to_subtype
  let E' := ⋃ g : H, g.val.symm '' E
  have he' : E'.Finite := finite_iUnion fun _ => he.image _
  obtain ⟨C, hC, good⟩ := hc.centers ht he'
  refine ⟨C + L, by linarith only [hl, hC], ?_⟩
  filter_upwards [fine_pos, good] with h hp ok
  let Z := {x // OrbitCenter H E' h x}
  obtain ⟨ι, fi, p, sep, cov⟩ := rosette hp (Subtype.val : Z → S)
    (fun x y => ∀ g k : H, h ≤ dist (g.val x) (k.val y))
    (fun x y he g k => (he k g).trans (dist_comm ..).le) (fun _ _ he => he 1 1)
  refine ⟨ι, fi, fun i => p i, fun A ha => ?_⟩
  have hl' := zero_lt_one.trans_le hl
  have hla : L ≤ A := by linarith only [hC, ha]
  have back (k : H) {x y : S} (d : dist x (k.val y) < h / A) :
      dist (k.val.symm x) y < h := by
    have inv := reach k⁻¹ x (k.val y)
    change dist (k.val.symm _) (k.val.symm _) ≤ _ at inv
    rw [k.val.symm_apply_apply] at inv
    exact lt_of_le_of_lt inv ((lt_div_iff₀' hl').mp
      (d.trans_le (div_le_div_of_nonneg_left hp.le hl' hla)))
  constructor
  · intro i j g k close
    have e : i = j := by
      by_contra ne
      exact (sep ne g k).not_gt (close.trans_le (div_le_self hp.le (hl.trans hla)))
    subst j
    have eq := ((p i).2.1 (k⁻¹ * g)).resolve_left (back k close).not_ge
    exact ⟨rfl, fun z hz => k.val.symm.injective ((eq hz).trans (k.val.symm_apply_apply z).symm)⟩
  · intro x
    obtain ⟨y, hy, near⟩ := ok x
    obtain ⟨i, no⟩ := cov ⟨y, hy⟩
    push Not at no
    obtain ⟨g, k, close⟩ := no
    have inv := (reach g⁻¹ _ _).trans (mul_le_mul_of_nonneg_left close.le hl'.le)
    change dist (g.val.symm (g.val y)) ((g⁻¹ * k).val (p i)) ≤ _ at inv
    rw [g.val.symm_apply_apply] at inv
    exact ⟨i, g⁻¹ * k, (dist_triangle ..).trans ((add_le_add near inv).trans (by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right ha hp.le))⟩
  · intro i g x hx
    have far := (p i).2.2 (g.val.symm x) (mem_iUnion.mpr ⟨g, x, hx, rfl⟩)
    exact le_of_not_gt fun d => far.not_gt (back g d)

-- Crew.array generalized here in c (à la Engrave cont'd; see there).
theorem pulseDahlia : MetricVelocity.SymmetricSampling := by
  intro S _ _ _ _ H hc ht E he
  obtain ⟨L, hl, reach⟩ := hc.reach ht
  obtain ⟨B, hb, garden⟩ := hc.garden ht he
  obtain ⟨K, hk, round⟩ := ht.tape.round
  let A := max (L * K) B
  have ba : B ≤ A := le_max_right ..
  have ka : L * K ≤ A := le_max_left ..
  have ha := hb.trans ba
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨b, hb', sm'⟩ := (nhdsGT_basis _).eventually_iff.mp (petite_eventually ha')
  refine ⟨A, b, ha, hb', ?_⟩
  filter_upwards [fine_pos, garden, round, fine_loaded (S := S) A]
    with h hp ⟨ι, fi, p, garden⟩ rnd loaded c csmall
  have sm := sm' csmall
  specialize garden A ba
  choose t r center lens using fun i => rnd (p i)
  let Z := Set.range (fun q : ι × H => q.2.val (p q.1))
  have : Finite H := hc.fin.to_subtype
  have : Finite Z := (finite_range _).to_subtype
  have ex (z : Z) : ∃ i, ∃ g : H, g.val (p i) = z := by
    obtain ⟨⟨i, g⟩, e⟩ := z.2
    exact ⟨i, g, e⟩
  choose i g val using ex
  let tile (z : Z) := pushBud hc (g z) (t (i z))
  have coord (z : Z) : tile z 0 = z :=
    (congrArg (g z).val (center (i z))).trans (val z)
  have l (z : Z) : Lens A h (tile z) (r (i z)) :=
    (pushBud_lens hc reach hl (g z) (lens _)).weaken ka
  let P (z : Z) := bud (tile z) (r (i z)) c
  have etch : Etch A h c P := by
    apply engrave ha hp sm tile _ l
    · intro z w ne
      rw [coord, coord, ← val, ← val]
      by_contra! d
      obtain ⟨eq, agree⟩ := garden.same _ _ _ _ d
      apply ne
      apply Subtype.ext
      rw [← val, ← val, agree (mem_closedBall_self hp.le), eq]
    · intro x
      obtain ⟨j, k, d⟩ := garden.cover x
      exact ⟨⟨_, ⟨(j, k), rfl⟩⟩, by rw [coord]; exact d⟩
  have pos := div_pos hp ha'
  have far (z : Z) (x) (hx : x ∈ E) : h / A ≤ dist x (P z).center := by
    change _ ≤ dist x (tile z 0)
    rw [coord, ← val]
    exact garden.avoid _ _ _ hx
  have inv (k : H) (z : Z) : ∃ w : Z, (P w).level = (P z).level ∧
      EqOn (k.val ∘ (P z).tile) (P w).tile (closedBall 0 ((P z).add widening).radius) := by
    let w : Z := ⟨_, ⟨(i z, k * g z), rfl⟩⟩
    obtain ⟨eq, agree⟩ := garden.same (i z) (i w) (k * g z) (g w) (by
      rw [val]
      exact (dist_self (w : S)).trans_lt pos)
    refine ⟨w, congrArg (fun j => Real.log (c * r j)) eq.symm, fun u hu => ?_⟩
    change (k * g z).val (t (i z) u) = (g w).val (t (i w) u)
    rw [← eq]
    apply agree
    rw [← center]
    have bound := (((lens (i z)).weaken
      ((le_mul_of_one_le_left (zero_le_one.trans hk) hl).trans ka)).bud_bounds sm).2
    exact closedBall_subset_closedBall (by linarith only [div_le_self hp.le ha, pos])
      (bound ⟨u, hu, rfl⟩)
  refine ⟨Z, inferInstance, P, etch, loaded etch.toNet, ?_, ?_, far, fun k hk => inv ⟨k, hk⟩⟩
  · intro k hk z
    obtain ⟨w, lev, eq⟩ := inv ⟨k, hk⟩ z
    refine ⟨w, eq (mem_closedBall_self (Real.exp_pos _).le), ?_⟩
    rw [Port.disk, Port.disk, ← image_comp,
      show (P w).radius = (P z).radius from congrArg Real.exp lev]
    exact (eq.mono (closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right widening_pos.le)))).image_eq
  · intro z
    refine Set.disjoint_left.mpr (fun x hx hz => ?_)
    have close : dist x (P z).center ≤ h / A / 3 := ((l z).bud_bounds sm).2 hz
    linarith only [far z x hx, close, pos]

/-- Equivariant holes. Even the coordinates match through 16-fold enlargements.
Centers can be kept away from any finite set (e.g., ramification points),
with separation comparable to spacing. -/
theorem Crew.array (hc : Crew H) (ht : Tame S) (E : Set S) (he : E.Finite) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ h in fine,
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h (tiny h) P ∧
        Loaded P ∧ (∀ g ∈ H, Invariant P g) ∧
        (∀ i, Disjoint E ((P i).add widening).disk) ∧
        (∀ i, ∀ x ∈ E, h / A ≤ dist x (P i).center) ∧
        (∀ g ∈ H, ∀ i, ∃ j, (P j).level = (P i).level ∧
          EqOn (g ∘ (P i).tile) (P j).tile (closedBall 0 ((P i).add widening).radius)) := by
  obtain ⟨A, b, hA, hb, up⟩ := pulseDahlia hc ht E he
  refine ⟨A, hA, ?_⟩
  filter_upwards [up, tiny_fine.eventually (Ioo_mem_nhdsGT hb)] with h uh small
  exact uh _ small

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
