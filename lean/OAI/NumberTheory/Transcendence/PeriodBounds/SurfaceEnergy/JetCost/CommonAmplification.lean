module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DirectSums
import OAI.NumberTheory.Transcendence.Schanuel.Window.Average

/-!
# Simultaneous seating

After a single large amplification at the origin, countably many ample stable
states can be seen exactly by raw states. The same then holds on any separable
slice, since having a particular seating register is a closed condition.

To take a single large amplification for requests `D n`, choose a register of
dimensions eventually a multiple of each of the requested dimensions.
This needs the technicality that in a comparison of e.g. a stable state amplified
by `D` at zero, and a raw state, it is safe to replace `D` by another register `E`
of *eventually* the same dimensions. To achieve this we use permutation gates
`D ◇ E ⇝ E ◇ D`.

Closure under interpolation modifies arguments from
`Schanuel.Disk.Interpolation`, including an adaptation
of `cell_loop` recording that the padding is at the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology LatticeAction Matrix
open scoped Kronecker

variable {ι : Type}

section
variable {w : ThermalScale ι} {X Y A B : ThermalReg w}

private def over (X : ThermalReg w) (d : A ◇ B ⇝ B ◇ A) :
    (X ◇ A) ◇ B ⇝ (X ◇ B) ◇ A := assocG ⨟ idG ⨷ d ⨟ invG assocG

private lemma mat_over (X : ThermalReg w) (d : A ◇ B ⇝ B ◇ A) {i}
    {P : Matrix (B i) (A i) ℂ} {Q : Matrix (A i) (B i) ℂ}
    (e : d.mat i = P ⊗ₖ Q) :
    (over X d).mat i = ((1 : Matrix (X i) (X i) ℂ) ⊗ₖ P) ⊗ₖ Q := by
  have t : (invG (assocG : (X ◇ B) ◇ A ⇝ _)).mat i =
      (Equiv.prodAssoc (X i) (B i) (A i)).symm.pmat ℂ := rfl
  rw [over, MatrixIso.mat_seq, MatrixIso.mat_seq, t, MatrixIso.mat_assocG,
    MatrixIso.mat_par, MatrixIso.mat_idG, e, Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  exact (mul_assoc ..).symm

private lemma perm_packet
    (h : ∀ᶠ i in w.U, Fintype.card (A i) = Fintype.card (B i)) :
    ComparableDims w A B ∧
    ∃ (P : PMat B A) (Q : PMat A B) (d : A ◇ B ⇝ B ◇ A),
      Fare w P 0 ∧ Fare w Q 0 ∧
      ∀ᶠ i in w.U, P i * Q i = 1 ∧ Q i * P i = 1 ∧ d.mat i = P i ⊗ₖ Q i := by
  constructor
  · refine ComparableDims.of_tendsto one_pos (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
    dsimp only
    rw [show A.dim i = B.dim i from congrArg _ hi, div_self (B.dim_pos i).ne']
  let p i := Fintype.card (A i) = Fintype.card (B i)
  let e i (hp : p i) := Fintype.equivOfCardEq hp
  classical
  refine ⟨(fun i => if hp : p i then (e i hp).pmat ℂ else 0),
    (fun i => if hp : p i then (e i hp).symm.pmat ℂ else 0),
    MatrixIso.perm (fun i => if hp : p i then (e i hp).prodCongr (e i hp).symm
      else Equiv.prodComm _ _),
    Fare.of_bound (h.mono fun i hi => ?_),
    Fare.of_bound (h.mono fun i hi => ?_),
    h.mono fun i hi => ?_⟩
  · rw [dite_eq_left hi, zero_div, Real.exp_zero]; exact Equiv.norm_pmat_le _
  · rw [dite_eq_left hi, zero_div, Real.exp_zero]; exact Equiv.norm_pmat_le _
  · dsimp only
    rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi, Equiv.pmat_prodCongr]
    simp only [← Equiv.pmat_trans]
    simp

end

variable [Sound] {W : Env ι} {X A B : ThermalReg W.thermalScale}

lemma Easy.exists_retract {M : PMat B A} {N : PMat A B}
    (h : Easy A B M) (k : Easy B A N) (e : ∀ᶠ i in W.U, N i * M i = 1) (x : Cell W A) :
    ∃ y : Cell W B, Sends x y M ∧ Sends y x N :=
  ⟨spill x (crop (cellO W B) x N) M, h.sends_spill .., h.spill_sends_iff.mpr
    ⟨(Sends.refl x).congr' (e.mono fun _ => Eq.symm), k.crop_sends ..⟩⟩

variable [HasCellAction]

lemma run_eq_of_sends {x : Cell W A} {y : Cell W B} {M : PMat B A} {N : PMat A B}
    (p : Sends x y M) (q : Sends y x N) (e : ∀ᶠ i in W.U, M i * N i = 1)
    {d : A ⇝ B} (hd : ∀ᶠ i in W.U, d.mat i = M i) :
    run d x = y := by
  have h := Cell.pushes_run d x
  have f := h.sends.congr' hd
  exact le_antisymm (h.le_iff.mpr (p.congr' (hd.mono fun _ => Eq.symm)))
    (sends_one.mp ((q.trans f).congr' e))

variable [Stabilize.{1,1}]

lemma sOrigin_pack (W : Env ι) (A B : ThermalReg W.thermalScale) :
    sOrigin W (A ◇ B) = sOrigin W A ⊠ sOrigin W B :=
  (congrArg _ ((HasCellAction.wired W).base_pair A B)).trans (Stable.pure_pack ..)

lemma change_chair [HasInterchange]
    (h : ∀ᶠ i in W.U, Fintype.card (A i) = Fintype.card (B i))
    (z : Cell W (X ◇ A)) :
    ∃ y : Cell W (X ◇ B), ∀ x : Stable (Cell W) X,
      dist (x ⊠ sOrigin W B) (Stable.pure y) =
      dist (x ⊠ sOrigin W A) (Stable.pure z) := by
  obtain ⟨p,P,Q,d,hP,hQ,e⟩ := perm_packet h
  have k : Easy (X ◇ A) (X ◇ B) (fun i => 1 ⊗ₖ P i) :=
    Easy.one.kron (.of p hP)
  have k' : Easy (X ◇ B) (X ◇ A) (fun i => 1 ⊗ₖ Q i) :=
    Easy.one.kron (.of p.symm hQ)
  obtain ⟨y,zy,yz⟩ := k.exists_retract k' (e.mono fun i hi => by
    rw [← mul_kronecker_mul, hi.2.1, Matrix.one_mul, one_kronecker_one]) z
  have f := Sends.origin_zero p hP
  have g := Sends.origin_zero p.symm hQ
  have r : run d (sOrigin W A ⊠ sOrigin W B) = sOrigin W B ⊠ sOrigin W A := by
    unfold sOrigin
    rw [← Stable.pure_pack, ← Stable.pure_pack, ← Stable.pure_run]
    refine congrArg _ (run_eq_of_sends (f.pack g) (g.pack f) ?_ (e.mono fun _ h => h.2.2))
    exact e.mono fun i hi => by rw [← mul_kronecker_mul, hi.1, hi.2.1, one_kronecker_one]
  have u : run (over X d) (Stable.pure z ⊠ sOrigin W B) =
      Stable.pure y ⊠ sOrigin W A := by
    unfold sOrigin
    rw [← Stable.pure_pack, ← Stable.pure_pack, ← Stable.pure_run]
    refine congrArg _ (run_eq_of_sends (zy.pack g) (yz.pack f) ?_
      (e.mono fun _ h => mat_over X d h.2.2))
    exact e.mono fun i hi => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        hi.1, hi.2.1, one_kronecker_one, one_kronecker_one]
  refine ⟨y, fun x => ?_⟩
  symm
  rw [← dist_pack_right _ _ (sOrigin W B), ← dist_run (over X d), u,
    over, run_seq, run_seq, run_assoc, run_par, run_id, r, run_inv_assoc, dist_pack_right]

omit [Sound] [HasCellAction] [Stabilize.{1,1}] in
lemma large_chair {w : ThermalScale ι} (D : ℕ → ThermalReg w) :
    ∃ B : ThermalReg w, ∀ n, ∃ A : ThermalReg w,
      ∀ᶠ i in w.U, Fintype.card ((D n ◇ A) i) = Fintype.card (B i) := by
  -- as Schanuel.Presentation.Cell Slow.exists
  have he : Tendsto w.eps w.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨w.eps_lim, .of_forall fun i => w.eps_pos i⟩
  obtain ⟨k,hk⟩ : ∃ k : ι → ℕ, Tendsto k w.U atTop :=
    ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp he)⟩
  let m (s : Finset ℕ) i := ∏ n ∈ s, Fintype.card (D n i)
  have pos s i : 0 < m s i := Finset.prod_pos fun _ _ => Fintype.card_pos
  let p (s : ι → Finset ℕ) : ThermalReg w := {
    idx i := Fin (m (s i) i)
    nonempty i := ⟨0, pos ..⟩ }
  refine ⟨p (fun i => Finset.range (k i)), fun n =>
    ⟨p (fun i => (Finset.range (k i)).erase n),
      (hk.eventually (eventually_gt_atTop n)).mono fun i hi => ?_⟩⟩
  change Fintype.card (D n i × Fin _) = Fintype.card (Fin _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Finset.mul_prod_erase _ (fun j => Fintype.card (D j i)) (Finset.mem_range.mpr hi)

/-! ## Amplitude -/

variable {x : Stable (Cell W) X}

lemma extend_chair (z : Cell W (X ◇ A)) (B : ThermalReg W.thermalScale) :
    dist (x ⊠ sOrigin W (A ◇ B)) (Stable.pure (run assocG (z ⊠ cellO W B))) =
      dist (x ⊠ sOrigin W A) (Stable.pure z) := by
  rw [sOrigin_pack, ← run_assoc, Stable.pure_run, Stable.pure_pack, dist_run]
  exact dist_pack_right ..

lemma Seat.extend {z : Cell W (X ◇ A)} (hx : Seat A x z) (B : ThermalReg W.thermalScale) :
    Seat (A ◇ B) x (run assocG (z ⊠ cellO W B)) := by
  apply Eq.symm
  exact dist_eq_zero.mp (by rw [extend_chair, hx, dist_self])

lemma closed_raw :
    IsClosed (Set.range (Stable.pure : Cell W X → _)) :=
  Stable.isometry_pure.isClosedEmbedding.isClosed_range

lemma closed_seated :
    IsClosed {x : Stable (Cell W) X | HasRawLift A x} :=
  closed_raw.preimage (isometry_pack_right (sOrigin W A)).continuous

lemma seat_pure (A : ThermalReg W.thermalScale) (z : Cell W X) :
    Seat A (Stable.pure z) (z ⊠ cellO W A) := Stable.pure_pack ..

lemma ample_pure (z : Cell W X) :
    Ample (Stable.pure z) := ⟨X, _, seat_pure X z⟩

lemma Ample.unpad (hx : Ample (x ⊠ sOrigin W A)) : Ample x := by
  obtain ⟨B,z,h⟩ := hx
  exact ⟨A ◇ B, run assocG z, by rw [Seat, Stable.pure_run, h, run_assoc, sOrigin_pack]⟩

lemma ample_approx [HasInterchange]
    (hx : ∀ ε : ℝ, 0 < ε → ∃ (A : ThermalReg W.thermalScale) (z : Cell W (X ◇ A)),
      dist (x ⊠ sOrigin W A) (Stable.pure z) ≤ ε) :
    Ample x := by
  obtain ⟨r,_,hp,hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose D z hz using fun n => hx _ (hp n)
  obtain ⟨B,hB⟩ := large_chair D
  refine ⟨B, closed_raw.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)⟩
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  obtain ⟨A,hA⟩ := hB n
  obtain ⟨y,e⟩ := change_chair hA (run assocG (z n ⊠ cellO W A))
  refine ⟨Stable.pure y, ⟨y,rfl⟩, ?_⟩
  rw [e, extend_chair]
  exact (hz n).trans_lt hn

lemma closed_ample [HasInterchange] :
    IsClosed {x : Stable (Cell W) X | Ample x} := by
  refine isClosed_of_closure_subset fun x hx => ample_approx fun ε he => ?_
  obtain ⟨y,⟨A,z,hz⟩,hy⟩ := Metric.mem_closure_iff.mp hx ε he
  exact ⟨A, z, by rw [hz, dist_pack_right]; exact hy.le⟩

lemma seated_countable [HasInterchange] {J : Type*} [Countable J] {X : J → ThermalReg W.thermalScale}
    {x : ∀ j, Stable (Cell W) (X j)} (h : ∀ j, Ample (x j)) :
    ∃ A, ∀ j, HasRawLift A (x j) := by
  cases isEmpty_or_nonempty J with
  | inl => exact ⟨ThermalReg.const _ Unit, fun j => isEmptyElim j⟩
  | inr =>
    obtain ⟨f,hf⟩ := exists_surjective_nat J
    choose D z hz using h
    obtain ⟨B,hB⟩ := large_chair (fun n => D (f n))
    refine ⟨B, fun j => ?_⟩
    obtain ⟨n,rfl⟩ := hf j
    obtain ⟨A,hA⟩ := hB n
    obtain ⟨y,e⟩ := change_chair hA (run assocG (z (f n) ⊠ cellO W A))
    exact ⟨y, Eq.symm (dist_eq_zero.mp (by rw [e, extend_chair, hz, dist_self]))⟩

lemma seated_separable [HasInterchange] {s : Set (Stable (Cell W) X)}
    (hs : TopologicalSpace.IsSeparable s) (h : ∀ x ∈ s, Ample x) :
    ∃ A, ∀ x ∈ s, HasRawLift A x := by
  obtain ⟨t,ht,hc,hd⟩ := hs.exists_countable_dense_subset
  have := hc.to_subtype
  obtain ⟨A,hA⟩ := seated_countable (fun x : t => h x.val (ht x.property))
  exact ⟨A, fun _ hx =>
    closure_minimal (fun x hx => hA ⟨x,hx⟩) closed_seated (hd hx)⟩

variable {Y : ThermalReg W.thermalScale} {y : Stable (Cell W) Y} {z : Stable (Cell W) X}

lemma seated_pair (hx : Ample x) (hy : Ample y) :
    ∃ D, HasRawLift D x ∧ HasRawLift D y := by
  obtain ⟨A,_,h⟩ := hx
  obtain ⟨B,_,k⟩ := hy
  obtain ⟨v,hv⟩ : HasRawLift (B ◇ A) y := ⟨_, k.extend A⟩
  exact ⟨A ◇ B, ⟨_, h.extend B⟩, run (idG ⨷ swapG) v, by
    rw [Seat, Stable.pure_run, hv, run_par, run_id, sOrigin_pack, run_swap, sOrigin_pack]⟩

namespace Seat
variable {u v : Cell W (X ◇ A)}

lemma origin (X A : ThermalReg W.thermalScale) :
    Seat A (sOrigin W X) (cellO W (X ◇ A)) := sOrigin_pack ..

lemma dist_eq (h : Seat A x u) (k : Seat A z v) :
    dist u v = dist x z := by
  rw [← Stable.dist_pure, h, k, dist_pack_right]

lemma gap_eq (h : Seat A x u) (k : Seat A z v) :
    gap u v = gap x z := by
  rw [← Stable.gap_pure, h, k, gap_pack_right]

lemma vol_eq (h : Seat A x u) :
    vol u = vol x := by
  rw [← Stable.vol_pure, h, vol_pack, Stable.vol_pure, vol_cellO, add_zero]

lemma le_iff (h : Seat A x u) (k : Seat A z v) :
    u ≤ v ↔ x ≤ z := by
  rw [← gap_eq_zero, h.gap_eq k, gap_eq_zero]

lemma strip_iff (h : Seat A x u) (k : Seat A z v) (r : ℝ) :
    Strip u v r ↔ Strip x z r := by
  rw [← Stable.strip_pure, h, k, strip_pack_right]

lemma join (h : Seat A x u) (k : Seat A z v) :
    Seat A (x ⊔ z) (u ⊔ v) := by rw [Seat, Stable.pure_sup, h, k, sup_pack]

lemma meet (h : Seat A x u) (k : Seat A z v) :
    Seat A (x ⊓ z) (u ⊓ v) := by rw [Seat, Stable.pure_inf, h, k, inf_pack]

lemma shift_by (h : Seat A x u) (r : ℝ) :
    Seat A (shift x r) (shift u r) := by rw [Seat, Stable.pure_shift, h, shift_pack]

end Seat

lemma Ample.join (hx : Ample x) (hz : Ample z) : Ample (x ⊔ z) :=
  let ⟨_,⟨_,h⟩,_,k⟩ := seated_pair hx hz
  ⟨_,_, h.join k⟩

lemma Ample.meet (hx : Ample x) (hz : Ample z) : Ample (x ⊓ z) :=
  let ⟨_,⟨_,h⟩,_,k⟩ := seated_pair hx hz
  ⟨_,_, h.meet k⟩

lemma Ample.shift_by (hx : Ample x) (r : ℝ) : Ample (shift x r) :=
  let ⟨_,_,h⟩ := hx
  ⟨_,_, h.shift_by r⟩

/-! ## Closure under interpolation -/

open Window Menu
variable [Supports]

omit [Stabilize.{1,1}] in
theorem origin_loop (u : C(Circle, Cell W A)) (a : Cell W A)
    {L ε : ℝ} (hL : 1 ≤ L) (hu : ∀ z, Strip (u z) a L) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (S : Pad W (A ◇ B)),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Strip (S z) (a ⊠ cellO W B) (2 * L)) ∧
      (∫ z, vol (u z) ∂OAI.Analysis.Harmonic.circleMeasure) ≤ vol (S 0) + ε ∧
      ∀ z, gap (S (edge z : Menu W.U).arg) (u (st W.U z) ⊠ cellO W B) ≤ ε := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min L (ε/3) from
    lt_min (by linarith) (by positivity))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hδ'
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.continuous) δ hδ
  have f : Continuous (fun z => vol (u z)) := continuous_vol.comp u.continuous
  obtain ⟨n,hn,hnr,hv⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hr) : ∀ᶠ n : ℕ in atTop, 10/(n : ℝ) < r).and
    ((sample_mean f).eventually (le_mem_nhds (sub_lt_self _ hδ))))).exists
  obtain ⟨B,S,hs,h₀,he⟩ := Supports.exists_pad hn (fun i => u (sample i)) a (fun _ => hu _) hδ
  refine ⟨B,S.gate swapG (boundedSurj_swap ..), fun z hz => ?_, ?_, fun z => ?_⟩
  · rw [← run_swap]
    exact (strip_run ..).mpr ((hs z hz).mono (by linarith))
  · change _ ≤ vol (run _ (S _)) + _
    rw [vol_run]
    linarith
  · obtain ⟨i,j,hi,hj,hij⟩ := he _ _ (tendsto_st W.U z)
    rw [← run_swap]
    change gap (run _ (S _)) _ ≤ _
    rw [gap_run]
    apply (gap_mono_left hij _).trans
    refine (gap_le_dist ..).trans ((dist_triangle _
      (cellO W B ⊠ (u (sample i) ⊔ u (sample j))) _).trans ?_)
    rw [dist_shift_self, abs_of_pos hδ, dist_pack_left]
    have d := (ShiftedLattice.dist_sup_le ..).trans (add_le_add
      (h (hi.trans_lt hnr)).le (h (hj.trans_lt hnr)).le)
    rw [sup_idem] at d
    linarith only [hd₂, d]

variable [HasInterchange]

lemma ample_cell_center (u : C(Circle, Cell W A))
    (v : C(Circle, Stable (Cell W) A)) (hv : ∀ w, v w = Stable.pure (u w))
    (a : Cell W A) {L : ℝ} (hL : 1 ≤ L) (hu : ∀ w, Strip (u w) a L) :
    Ample (wCenter v) := by
  refine ample_approx (fun ε hε => ?_)
  obtain ⟨δ,hδ,e⟩ := exists_pos_mul_lt (sq_pos_of_pos hε) (24 * L)
  obtain ⟨B,S,hs,hvol,hgap⟩ := origin_loop u a hL hu hδ
  refine ⟨B, S 0, ?_⟩
  let b := wCenter v ⊠ sOrigin W B
  let p := Stable.pure (a ⊠ cellO W B)
  let t := Stable.pure (S 0)
  have ht : Strip t p (2 * L) :=
    (Stable.strip_pure ..).mpr (hs 0 (by simp))
  have hb : Strip b p (2 * L) := by
    rw [show p = _ from Stable.pure_pack a (cellO W B)]
    apply (strip_pack_right ..).mpr
    rw [← wCenter_const (Stable.pure a)]
    exact strip_wCenter (fun w => by
      rw [hv, ContinuousMap.const_apply, Stable.strip_pure]
      exact (hu w).mono (by linarith))
  have vol_le : vol b ≤ vol t + δ := by
    simpa only [b, t, sOrigin, vol_pack, vol_wCenter, hv, Stable.vol_pure,
      vol_cellO, add_zero] using hvol
  have tgap : gap t b ≤ δ := by
    have test := ((full_center v).tensor (Full.const (sOrigin W B))).gap_to S.ribbon.supported
    refine test.le_const (fun z => ?_)
    simp only [plate_edge, hv, sOrigin, ← Stable.pure_pack, Stable.gap_pure]
    exact hgap z
  have bgap : gap b t ≤ 2 * δ := by
    rw [gap] at tgap
    rw [gap, sup_comm]
    linarith only [tgap, vol_le]
  apply le_of_sq_le_sq _ hε.le
  apply (Disk.sq_le hb ht).trans
  rw [dist_self, sq, mul_zero, add_zero]
  exact (mul_le_mul_of_nonneg_left (add_le_add bgap tgap) (by linarith)).trans
    (by linarith only [e])

lemma ample_center (u : C(Circle, Stable (Cell W) X)) (h : ∀ w, Ample (u w)) :
    Ample (wCenter u) := by
  obtain ⟨A,hA⟩ := seated_separable (TopologicalSpace.isSeparable_range u.continuous)
    (Set.forall_mem_range.mpr h)
  let F : C(Circle, Cell W (X ◇ A)) → C(Circle, Stable (Cell W) (X ◇ A)) :=
    fun v => ⟨_, Stable.isometry_pure.continuous.comp v.continuous⟩
  have cf : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry _ (Stable.isometry_pure.continuous.comp
      continuous_eval)
  choose v hv using Set.forall_mem_range.mp hA
  have vc : Continuous v := Stable.isometry_pure.isEmbedding.continuous_iff.mpr (by
    rw [show Stable.pure ∘ v = _ from funext hv]
    exact (isometry_pack_right _).continuous.comp u.continuous)
  have e := PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ (sOrigin W A))
    (F ⟨v,vc⟩) (fun w => (hv w).symm)
  rw [wCenter_const] at e
  apply Ample.unpad (A := A)
  rw [e]
  refine closure_minimal ?_
    (closed_ample.preimage (continuous_wCenter.comp cf))
    (dense_strip_loops (cellO W _) ⟨v,vc⟩)
  rintro v' ⟨L,_,hl⟩
  exact ample_cell_center v' (F v') (fun _ => rfl) (cellO W _) (le_max_left 1 L)
    (fun z => (hl z).mono (le_max_right ..))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
