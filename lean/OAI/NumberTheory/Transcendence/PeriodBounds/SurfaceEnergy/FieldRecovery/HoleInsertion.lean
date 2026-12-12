module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.BarrierEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.ScalarCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws

/-!
# A gate comparison

We want to compare **two** fine samples, or a fine sample and
a coarser configuration. Outcomes (in subsequent files):
sampling and fixed-disk estimates (§C.7 of *Arithmetic estimates*);
exact cost of the filled solution (§C.9).
This file develops one inequality that does the heavy lifting
in all three proofs.

Fix test holes `P` that we want to insert into a much finer
stippled sample `Q` of a map `f`. For insertion, by the FluxComparison
estimates it's enough to control each solution on a log-collar of
each test hole.

Unsurprisingly one can use local size bounds of `f` on the
corresponding enlarged holes. We allow first **deleting** all the
sample that meets a fixed closed set `L`, provided that for
each test hole there is a relatively clopen patch (containing
the enlarged hole) of `L` with the same size bound throughout.

Reason: on the patch's approach (a shell outside `L`), the
intact sample serves as a gate; more precisely, the Shield
barrier gives a bound there, and that suffices on the inside
by the maximum principle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

variable {ι κ : Type}

/-- Error allowed when inserting test holes. -/
def toll (w : ℝ) (M : ι → ℝ) : ℝ :=
  (Real.pi / w) * ∑' i, (M i) ^ 2

theorem toll_nonneg {w : ℝ} (hw : 0 ≤ w) (M : ι → ℝ) :
    0 ≤ toll w M :=
  mul_nonneg (div_nonneg Real.pi_pos.le hw) (tsum_nonneg fun _ => sq_nonneg _)

theorem continuous_toll [Finite ι] (w : ℝ) :
    Continuous (toll w : (ι → ℝ) → ℝ) := by
  let := Fintype.ofFinite ι
  unfold toll
  simp only [tsum_fintype]
  fun_prop

section Insert

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : ι → Port S} {Q : κ → Port S}

theorem join_legal (hp : Legal P) (hq : Legal Q)
    (hd : ∀ i j, Disjoint (P i).disk (Q j).disk) :
    Legal (Sum.elim P Q) where
  sound
    | .inl i => hp.sound i
    | .inr i => hq.sound i
  disjoint := by
    rintro (i|i) (j|j) h
    · exact hp.disjoint (ne_of_apply_ne _ h)
    · exact hd i j
    · exact (hd j i).symm
    · exact hq.disjoint (ne_of_apply_ne _ h)

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [IsSurface S] [CompactSpace S] [Finite ι] [Finite κ]

/-- Compare by inserting P into Q. A selection at each stage suffices. -/
theorem insert_test [FluxComparison.{u}]
    {w : ℝ} (hw : 0 < w) (hp : Legal (puff P w)) (hq : Legal Q)
    (hd : ∀ i j, Disjoint ((P i).add w).disk (Q j).disk)
    {a : ι → X} {b : κ → X} {D : ι → ℝ}
    (rim : ∀ s : ℝ, s ≤ 0 → Legal (Sum.elim (puff P s) Q) →
      ∃ f, Filled (Sum.elim (puff P s) Q) (Sum.elim a b) f ∧
        ∀ i, ∀ x ∈ ((P i).add w).disk, dist (a i) (f x) ≤ D i) :
    fee P a ≤ fee Q b + toll w D := by
  have hj := join_legal (hp.puff_base hw.le) hq (fun i j =>
    (hd i j).mono_left ((P i).disk_subset_add hw.le))
  have charges := FluxComparison.rules hj X
  let part := range (Sum.inl : ι → ι ⊕ κ)
  have both (i : ι) : Width (Sum.elim P Q) (.inl i) w := by
    refine ⟨hw, hp.sound i, ?_⟩
    rintro (j|j) hn
    · exact (hp.width hw i).clear j (ne_of_apply_ne _ hn)
    · exact (hd i j).mono_left ((P i).add w).core_subset_disk
  let D' := Sum.elim D (fun _ : κ => 0)
  have e : toll w D = ∑' i : part, Real.pi * D' i ^ 2 / w := by
    rw [← (Equiv.ofInjective _ Sum.inl_injective).tsum_eq]
    rw [toll, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    change _ = _ * D i ^ 2 / w
    ring
  rw [e]
  refine (charges.delete (Sum.elim a b) Sum.inl_injective).trans
    (charges.insert _ Sum.inr_injective (s := part) ?_ (w := fun _ => w) (D := D') ?_ ?_)
  · ext i
    cases i <;> simp [part]
  · rintro _ ⟨i, rfl⟩
    exact both i
  intro h hh
  have hs := neg_nonpos.mpr hh
  have l := hs.trans hw.le
  obtain ⟨f, hf, bound⟩ := rim _ hs (join_legal (hp.puff_mono l) hq
    (fun i j => (hd i j).mono_left ((P i).disk_mono l)))
  have p : drain (Sum.elim P Q) part h = Sum.elim (puff P (-h)) Q := by
    funext i
    cases i <;> simp [drain, part, puff]
  refine ⟨f, p.symm ▸ hf, ?_⟩
  rintro _ ⟨i, rfl⟩ z
  exact bound i _ ((P i).read_mem _ _)

end Insert

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
  {X : Type u} [MetricSpace X]

/-- Survivors when deleting near `L`. -/
def keep (Q : κ → Port S) (L : Set S) : Set κ :=
  {j | Disjoint L ((Q j).add widening).disk}

/-- More general than controlling oscillation of f on the test enlargements.
E.g. the mask can also include closed sets of constancy. -/
structure Mask (P : ι → Port S) (w : ℝ) (L : Set S) (a : ι → X) (f : S → X)
    (M : ι → ℝ) : Prop where
  around (i : ι) : ((P i).add w).disk ⊆ L
  patch (i : ι) : ∃ K N : Set S, IsClosed K ∧ IsClosed N ∧ L = K ∪ N ∧ Disjoint K N ∧
    ((P i).add w).disk ⊆ K ∧ ∀ x ∈ K, dist (a i) (f x) ≤ M i ∧
      ∀ j, x ∈ ((P j).add w).disk → dist (a i) (a j) ≤ M i

/-- Data approximate f even when compared throughout disks. -/
def Washed (Q : κ → Port S) (b : κ → X) (f : S → X) (ε : ℝ) : Prop :=
  ∀ j, ∀ z ∈ (Q j).disk, dist (f z) (b j) ≤ ε

variable [IsSurface S] [CompactSpace S]
  {P : ι → Port S} {L : Set S} {w : ℝ} {a : ι → X} {f : S → X} {M : ι → ℝ} {A ε : ℝ}

section Rim

variable [WSpace X]

/-- Local control throughout insertion. -/
theorem Mask.rim (m : Mask P w L a f M) (hf : Continuous f)
    (hp : Legal (puff P w)) (i : ι)
    (ht : Tape S) (ha : 0 < A) (B : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ h in fine, ∀ (c : ℝ), |Real.log c| ≤ B / √h →
      ∀ {κ : Type} (Q : κ → Port S), BufferedNet A h c Q →
      ∀ b, Washed Q b f ε →
      ∀ (s : ℝ), s ≤ w →
      let R := Sum.elim (puff P s) ((keep Q L).domRestrict Q)
      IsOpen (ocean R) →
      ∀ u, Filled R (Sum.elim a ((keep Q L).domRestrict b)) u →
        (∀ x, dist (a i) (u x) ≤ C) →
      ∀ x ∈ ((P i).add w).disk, dist (a i) (u x) ≤ M i + 3 * ε := by
  obtain ⟨K, N, k, n, eq, hd, onK, low⟩ := m.patch i
  have nonneg := dist_nonneg.trans (low _ (onK ((P i).add w).center_mem_disk)).1
  let V := Nᶜ ∩ {x | dist (a i) (f x) < M i + ε}
  have op : IsOpen V := n.isOpen_compl.inter
    (isOpen_lt (continuous_const.dist hf) continuous_const)
  obtain ⟨U, opU, kU, cl⟩ := normal_exists_closure_subset k op
    (fun x hx => ⟨disjoint_left.mp hd hx,
      (low x hx).1.trans_lt (lt_add_of_pos_right _ he)⟩)
  obtain ⟨δ, d, seam⟩ := isClosed_frontier.isCompact.exists_cthickening_subset_open
    (op.inter k.isOpen_compl)
    (show frontier U ⊆ V ∩ Kᶜ from fun x hx => ⟨cl hx.1, fun hX =>
      hx.2 (opU.subset_interior_iff.mpr (Subset.refl _) (kU hX))⟩)
  have dd := half_pos d
  have small : ∀ᶠ h in fine, 2 * (A * h) ≤ δ / 2 :=
    ((fine_small.const_mul A).const_mul 2).eventually (ge_mem_nhds (by simpa using dd))
  filter_upwards [shield ht ha B hC dd 1, small,
    fine_small.eventually (ge_mem_nhds he)] with h gate size tinyH
  intro c hc κ Q net b wash s hs R hR u hu high x hx
  have localLow : ∀ y ∈ V, y ∉ ocean R →
      dist (a i) (u y) ≤ M i + 2 * ε := by
    intro y hy off
    obtain ⟨j, hj⟩ := not_forall_not.mp (mt mem_ocean.mpr off)
    rw [hu.eq j hj]
    cases j with
    | inl j =>
      have hw := (P j).disk_mono hs hj
      have hL := m.around j hw
      rw [eq] at hL
      have on : y ∈ K := hL.resolve_right hy.1
      exact ((low y on).2 j hw).trans (le_add_of_nonneg_right (by positivity))
    | inr j =>
      change dist (a i) (b j) ≤ _
      rw [two_mul, ← add_assoc]
      exact (dist_triangle _ _ _).trans (add_le_add (le_of_lt hy.2) (wash j y hj))
  have sh := (WeakHarmonic.const (a i)).sh_dist hu.weakHarmonic
  have cont : Continuous (fun x => dist (a i) (u x)) := continuous_const.dist hu.continuous
  have gateLow (y : S) (hy : y ∈ frontier U) : dist (a i) (u y) ≤ M i + 3 * ε := by
    have sub : closedBall y δ ⊆ V ∩ Kᶜ :=
      (closedBall_subset_cthickening hy _).trans seam
    have sub' : closedBall y (δ / 2) ⊆ V :=
      (closedBall_subset_closedBall (half_le_self d.le)).trans (sub.trans inter_subset_left)
    refine (gate c hc κ Q net (a := M i + 2 * ε) y (by positivity)
      cont.continuousOn sh (fun z _ => high z)
      (fun z hz => localLow z (sub' hz)) ?_).trans (by rw [pow_one]; linarith only [tinyH])
    intro j z hz hzj
    apply localLow z (sub' hz)
    have keepj : j ∈ keep Q L := by
      rw [keep, mem_ofPred_eq]
      refine disjoint_right.mpr fun v hv => ?_
      have near := net.near j hv ((Q j).disk_subset_add widening_pos.le hzj)
      have close := near.trans ((mul_le_mul_of_nonneg_left (halo_le ha net.pos net.rel)
        zero_le_two).trans size)
      have ok := sub ((dist_triangle v z y).trans
        ((add_le_add close (mem_closedBall.mp hz)).trans_eq (add_halves _)))
      rw [eq]
      exact not_or.mpr ⟨ok.2, ok.1.1⟩
    exact fun h => mem_ocean.mp h (.inr ⟨j, keepj⟩) hzj
  refine le_of_plateau isClosed_closure.isCompact cont.continuousOn
    (subset_closure (kU (onK hx))) ?_ ?_
  · intro y _ hy h
    have hU : y ∈ interior U := not_not.mp fun hn => h.not_ge (gateLow y ⟨hy, hn⟩)
    have hR' : y ∈ ocean R := not_not.mp fun hn =>
      h.not_ge ((localLow y (cl hy) hn).trans (by linarith only [he]))
    exact ⟨interior_mono subset_closure hU, sh.of_localMax (hR.interior_eq.symm ▸ hR')⟩
  · refine ⟨(R (.inl i)).center, ?_, fun _ => ?_⟩
    · rw [← connectedComponent_eq ((hp.sound i).component hx)]
      exact mem_connectedComponent
    · rw [hu.eq _ (R (.inl i)).center_mem_disk]
      simpa using (by positivity : (0:ℝ) ≤ M i + 3 * ε)

end Rim

omit [IsSurface S] [CompactSpace S] in
theorem Net.ports {h c : ℝ} (n : Net A h c P) : Legal P :=
  n.legal.puff_base widening_pos.le

omit [IsSurface S] in
theorem washed (hf : Continuous f) (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ h in fine, ∀ (c : ℝ) {κ : Type} (Q : κ → Port S), BufferedNet A h c Q →
      ∀ b, (∀ j, dist (b j) (sample Q f j) ≤ ε / 2) →
        Washed Q b f ε := by
  obtain ⟨δ, d, uc⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous hf) _ (half_pos he)
  have t := fine_small.const_mul A
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds d)] with h hh c κ Q n b hb j x hx
  have near := n.dist_halo j ((Q j).disk_subset_add widening_pos.le hx)
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (uc (near.trans ((halo_le ha n.pos n.rel).trans hh)))
      (hb j)).trans_eq (add_halves ε))

section Gate

variable [Finite ι] [WSpace X] [Space X]
  [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [Water.{u}] [FluxComparison.{u}]

/-- Gate inequality (`ε` is slack on the fee). -/
theorem Mask.gate (m : Mask P w L a f M) (hf : Continuous f)
    (hw : 0 < w) (hp : Legal (puff P w))
    (ht : Tape S) (ha : 0 < A) (B : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ h in fine, ∀ (c : ℝ), |Real.log c| ≤ B / √h →
      ∀ (κ : Type) [Finite κ] (Q : κ → Port S), BufferedNet A h c Q →
      ∀ b, (∀ j, dist (b j) (sample Q f j) ≤ δ) →
      fee P a < fee ((keep Q L).domRestrict Q) ((keep Q L).domRestrict b) + toll w M + ε := by
  have t : Tendsto (fun η => toll w (fun i => M i + 3 * η)) fine (𝓝 (toll w M)) := by
    refine (continuous_toll w).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i => ?_))
    simpa using (fine_small.const_mul 3).const_add (M i)
  obtain ⟨η, e, error⟩ := (fine_pos.and (t.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  let p : X := Classical.ofNonempty
  obtain ⟨r, rp, ball⟩ := ((isCompact_range hf).isBounded.union
    (finite_range a).isBounded).subset_ball_lt 0 p
  have ab (i : ι) : dist (a i) p ≤ r := le_of_lt (ball (.inr ⟨i, rfl⟩))
  refine ⟨η / 2, half_pos e, ?_⟩
  have e' := eventually_all.mpr fun i =>
    m.rim hf hp i ht ha B (C := r + (η + r)) (by positivity) e
  filter_upwards [washed hf ha e, e'] with h wash rim c hc κ fin Q n b hb
  rw [add_assoc]
  refine lt_of_le_of_lt ?_ (add_lt_add_of_le_of_lt le_rfl error)
  refine insert_test hw hp (n.ports.comp Subtype.val_injective)
    (fun i j => ?_) (fun s hs legal => ?_)
  · exact (show Disjoint L _ from j.property).mono (m.around i)
      ((Q j).disk_subset_add widening_pos.le)
  obtain ⟨u, hu, ball'⟩ := (Water.supply legal X).ball (p := p)
    (a := Sum.elim a ((keep Q L).domRestrict b)) (M := η + r) (by positivity) (by
      rintro (i|j)
      · exact (ab i).trans (le_add_of_nonneg_left e.le)
      · exact (dist_triangle (b j) (sample Q f j) p).trans
          (add_le_add ((hb j).trans (half_le_self e.le))
            (le_of_lt (ball (.inl ⟨(Q j).center, rfl⟩)))))
  refine ⟨u, hu, fun i =>
    rim i c hc Q n b (wash c Q n b hb) s (hs.trans hw.le)
      legal.isOpen_ocean u hu (fun x =>
        (dist_triangle_right _ _ p).trans (add_le_add (ab i) (ball' x)))⟩

end Gate

omit [IsSurface S] [CompactSpace S] in
/-- Mask from finitely many disjoint closed blocks. -/
theorem mask_blocks {B : Type*} [Finite B]
    (patch : B → Set S) (c : ι → B)
    (cl : ∀ t, IsClosed (patch t)) (dis : Pairwise fun s t => Disjoint (patch s) (patch t))
    (fits : ∀ i, ((P i).add w).disk ⊆ patch (c i))
    (low : ∀ i, ∀ x ∈ patch (c i), dist (a i) (f x) ≤ M i)
    (same : ∀ i j, c i = c j → dist (a i) (a j) ≤ M i) :
    Mask P w (⋃ t, patch t) a f M where
  around i := (fits i).trans (subset_iUnion _ _)
  patch i := by
    refine ⟨patch (c i), ⋃ t : {t // t ≠ c i}, patch t, cl _,
      isClosed_iUnion_of_finite (fun t => cl _), ?_,
      disjoint_iUnion_right.mpr (fun t => dis t.2.symm), fits i,
      fun x hx => ⟨low i x hx, fun j hj =>
        same i j (not_not.mp fun h => disjoint_left.mp (dis h) hx (fits j hj))⟩⟩
    refine Subset.antisymm (iUnion_subset fun t => ?_)
      (union_subset (subset_iUnion _ _) (iUnion_subset fun t => subset_iUnion _ _))
    obtain rfl | h := eq_or_ne t (c i)
    · exact subset_union_left
    · exact (subset_iUnion (fun t : {t // t ≠ c i} => patch t) ⟨t, h⟩).trans subset_union_right

omit [IsSurface S] [CompactSpace S] in
/-- For larger relative sizes, we can still get BufferedNet by shrinking. -/
theorem etch_shrink {h c : ℝ} (n : Etch A h c P ∨ BufferedNet A h c P) :
    Net A h c P ∧ ∃ s : ℝ, s ≤ 0 ∧ BufferedNet (loose A) h c (puff P s) := by
  rcases n with n | n
  · have hA : 1 ≤ 16*A := one_le_mul_of_one_le_of_one_le (by norm_num) n.one_le
    have p := zero_lt_one.trans_le hA
    let s := -Real.log (16*A)
    have hs : s ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hA)
    have e : Real.exp s = (16*A)⁻¹ := by rw [Real.exp_neg, Real.exp_log p]
    refine ⟨n.toNet, s, hs, n.rescale ?_ ?_ ?_⟩
    · rw [e]
      exact ⟨le_rfl, inv_le_one_of_one_le₀ hA⟩
    · rw [e, mul_inv_cancel₀ p.ne', one_mul]
      exact n.rel.2
    · rw [puff_puff]
      exact n.legal.puff_mono (add_le_of_nonpos_left hs)
  · refine ⟨n.toNet, 0, le_rfl, ?_⟩
    rw [puff_zero]
    exact n.weaken (loose_ge A)

variable [Finite ι] [WSpace X] [Space X]
  [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [Water.{u}] [FluxComparison.{u}]

/-- The fine fee beats any strict coarse net-of-error test. -/
theorem gate (hf : Continuous f)
    (hw : 0 < w) (hp : Legal (puff P w))
    (low : ∀ i, ∀ x ∈ ((P i).add w).disk, dist (a i) (f x) ≤ M i)
    (ht : Tape S) (A B : ℝ)
    {r : ℝ} (hr : r < fee P a - toll w M) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ h in fine, ∀ (c : ℝ), |Real.log c| ≤ B / √h →
      ∀ (κ : Type) [Finite κ] (Q : κ → Port S),
        Etch A h c Q ∨ BufferedNet A h c Q →
      ∀ b, (∀ j, dist (b j) (sample Q f j) ≤ δ) →
        r < fee Q b := by
  have m := mask_blocks (P := P) (w := w) (fun i => ((P i).add w).disk) id
    (fun i => (hp.sound i).closed) (fun _ _ h => hp.disjoint h)
    (fun _ => Subset.rfl) low (by
      intro i j eq
      change i = j at eq
      subst j
      rw [dist_self]
      exact dist_nonneg.trans (low i _ ((P i).add w).center_mem_disk))
  obtain ⟨δ, d, g⟩ := m.gate hf hw hp ht
    (A := max (loose A) 1) (zero_lt_one.trans_le (le_max_right ..)) B (sub_pos.mpr hr)
  refine ⟨δ, d, ?_⟩
  filter_upwards [g] with h gh c hc κ fin Q n b hb
  obtain ⟨net, s, hs, stip⟩ := etch_shrink n
  have h' := gh c hc κ _ (stip.weaken (le_max_left ..)) b hb
  let keepers := keep (puff Q s) (⋃ i, ((P i).add w).disk)
  have less : fee (keepers.domRestrict (puff Q s)) (keepers.domRestrict b) ≤ fee Q b :=
    ((FluxComparison.rules stip.ports X).delete b Subtype.val_injective).trans
      ((FluxComparison.rules net.ports X).shrink b (r := fun _ => s) (fun _ => hs))
  refine lt_of_lt_of_le ?_ less
  unfold keepers
  linarith only [h']

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
