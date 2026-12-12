module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.RankInequality

/-!
# Amplification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology Matrix
open scoped Kronecker

theorem Stock.of_prerequisites :
    Sound → HasCellAction → Stabilize.{1,1} → HasInterchange → Window.Supports → Stock :=
  fun a b c d e => ⟨a,b,c,d,e⟩

variable {ι : Type}

section
variable {w : ThermalScale ι} {X Y : ThermalReg w} {M : PMat Y X}

lemma Easy.ampLeft (h : Easy X Y M) (Z : ThermalReg w) :
    Easy (Z ◇ X) (Z ◇ Y) (fun i => 1 ⊗ₖ M i) :=
  Easy.one.kron h

end

variable [Sound] [HasCellAction] [Stabilize.{1,1}] {W : Env ι}
  {X Y Z A B : ThermalReg W.thermalScale}
  {x : LocusState W X} {y : LocusState W Y} {M : PMat Y X}

lemma Seat.pack_pure {u : Cell W (X ◇ A)} (h : Seat A x u)
    (z : Cell W Z) :
    Seat A (x ⊠ Stable.pure z)
      (run (invG assocG) (run (idG ⨷ swapG) (run assocG (u ⊠ z)))) := by
  rw [Seat, Stable.pure_run, Stable.pure_run, Stable.pure_run, Stable.pure_pack,
    h, run_assoc, run_par, run_id, run_swap, run_inv_assoc]

lemma Ample.pack_pure (h : Ample x) (z : Cell W Z) :
    Ample (x ⊠ Stable.pure z) :=
  let ⟨_, _, s⟩ := h
  ⟨_, _, s.pack_pure z⟩

lemma Seat.gate {u : Cell W (X ◇ A)} (h : Seat A x u) (g : X ⇝ Y) :
    Seat A (run g x) (run (g ⨷ idG) u) := by
  rw [Seat, Stable.pure_run, h, run_par, run_id]

lemma Ample.gate (h : Ample x) (g : X ⇝ Y) : Ample (run g x) :=
  let ⟨_,_,s⟩ := h
  ⟨_,_, s.gate g⟩

lemma Ample.pack (hx : Ample x) (hy : Ample y) : Ample (x ⊠ y) := by
  obtain ⟨A,z,h⟩ := hy
  apply Ample.unpad (A := A)
  rw [← run_inv_assoc, ← h]
  exact (hx.pack_pure z).gate _

variable [HasInterchange]

namespace Easy

lemma sLeak_run (h : Easy X Y M) {N : PMat B A} (k : Easy A B N)
    (f : X ⇝ A) (g : Y ⇝ B)
    (e : ∀ i, g.mat i * M i = N i * f.mat i) (hx : Ample x) (hy : Ample y) :
    sLeak (run f x) (run g y) N = sLeak x y M := by
  obtain ⟨D,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  rw [k.sLeak_seat (a.gate f) (b.gate g), h.sLeak_seat a b]
  exact (h.amp D).leak_run (k.amp D) _ _ (fun i => by
    rw [MatrixIso.mat_par, MatrixIso.mat_par, MatrixIso.mat_idG,
      ← mul_kronecker_mul, ← mul_kronecker_mul, e]) _ _

lemma sLeak_pack_pure (h : Easy X Y M) (hx : Ample x) (hy : Ample y) (z : Cell W Z) :
    sLeak (x ⊠ Stable.pure z) (y ⊠ Stable.pure z) (fun i => M i ⊗ₖ 1) = sLeak x y M := by
  obtain ⟨D,⟨_,a⟩,_,b⟩ := seated_pair hx hy
  rw [(h.amp Z).sLeak_seat (a.pack_pure z) (b.pack_pure z), h.sLeak_seat a b,
    ← h.leak_assoc, run_inv', run_inv', h.leak_tail, h.leak_extended]

lemma sLeak_pack (h : Easy X Y M) (hx : Ample x) (hy : Ample y)
    {z : LocusState W Z} (hz : Ample z) :
    sLeak (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) = sLeak x y M := by
  obtain ⟨D,w,a⟩ := hz
  have hza : Ample z := ⟨D,w,a⟩
  rw [← (h.amp Z).sLeak_pad (hx.pack hza) (hy.pack hza) D,
    ← ((h.amp Z).amp D).sLeak_run (h.amp (Z ◇ D)) assocG assocG (fun i => by
      -- as Wide
      rw [MatrixIso.mat_assocG, MatrixIso.mat_assocG, Equiv.pmat_mul, Equiv.mul_pmat]
      ext ⟨_,_,_⟩ ⟨⟨_,_⟩,_⟩
      simp [Matrix.one_apply, ← ite_and, and_comm])
      ((hx.pack hza).pad D) ((hy.pack hza).pad D),
    run_assoc, run_assoc, ← a, h.sLeak_pack_pure hx hy]

lemma sLeak_packLeft (h : Easy X Y M) (hx : Ample x) (hy : Ample y)
    {z : LocusState W Z} (hz : Ample z) :
    sLeak (z ⊠ x) (z ⊠ y) (fun i => 1 ⊗ₖ M i) = sLeak x y M := by
  rw [← run_swap x z, ← run_swap y z,
    (h.amp Z).sLeak_run (h.ampLeft Z) swapG swapG (fun i => by
      rw [MatrixIso.mat_swapG, MatrixIso.mat_swapG, Equiv.pmat_mul, Equiv.mul_pmat]
      ext ⟨_,_⟩ ⟨_,_⟩
      exact mul_comm ..) (hx.pack hz) (hy.pack hz),
    h.sLeak_pack hx hy hz]

lemma sLeak_gate (g : X ⇝ Y) (h : Easy X Y g.mat)
    (hx : Ample x) (hy : Ample y) :
    sLeak x y g.mat = gap (run g x) y := by
  rw [← h.sLeak_run Easy.one g idG (fun i => by
    rw [MatrixIso.mat_idG, Pi.one_apply]) hx hy, run_id, sLeak_one (hx.gate g) hy]

end Easy

omit [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] in
lemma rank_cond_one (w : ThermalScale ι) (X Y : ThermalReg w) (M : PMat Y X) :
    ∀ b > (1 : ℝ), ∀ᶠ i in w.U, ((M i).rank : ℝ) / Y.dim i ≤ b :=
  fun _ hb => Eventually.of_forall fun i =>
    le_trans ((div_le_one (Y.dim_pos i)).mpr
      (Nat.cast_le.mpr (M i).rank_le_card_height)) hb.le

lemma sLeak_origin {r : ℝ} (p : ComparableDims W.thermalScale X Y) (h : Fare W M r) :
    sLeak (sOrigin W X) (sOrigin W Y) M ≤ max r 0 := by
  simpa using sLeak_bound (s := 0) (t := 0) p h
    (ample_pure (cellO W X)) (ample_pure (cellO W Y))
    (by rw [shift_zero]) (by rw [shift_zero])
    (rank_cond_one W.thermalScale X Y M)

lemma sLeak_scalar {r : ℝ} (p : ComparableDims W.thermalScale X Y) (h : Fare W M r)
    {z : LocusState W Z} (hz : Ample z) :
    sLeak (z ⊠ sOrigin W X) (z ⊠ sOrigin W Y) (fun i => 1 ⊗ₖ M i) ≤ max r 0 := by
  rw [(Easy.of p h).sLeak_packLeft (ample_pure _) (ample_pure _) hz]
  exact sLeak_origin p h

omit [HasInterchange] in
lemma Ample.visor (hx : Ample x) {z : LocusState W X} (hz : Ample z) (r : ℝ) :
    Ample (clip x z r) :=
  (hx.meet (hz.shift_by _)).join (hz.shift_by _)

lemma Easy.sLeak_tendsto (h : Easy X Y M) {ι' : Type*} {l : Filter ι'}
    {u : ι' → LocusState W X} {v : ι' → LocusState W Y}
    (hx : Ample x) (hy : Ample y)
    (hu : ∀ a, Ample (u a)) (hv : ∀ a, Ample (v a))
    (tu : Tendsto u l (𝓝 x)) (tv : Tendsto v l (𝓝 y)) :
    Tendsto (fun a => sLeak (u a) (v a) M) l (𝓝 (sLeak x y M)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun a => h.sLeak_dist (hu a) hx (hv a) hy) ?_
  rw [tendsto_iff_dist_tendsto_zero] at tu tv
  simpa using (tu.const_mul (W.ratio X.bulk Y.bulk)).add tv

lemma Easy.sLeak_negligible (h : Easy X Y M) (hx : Ample x) (hy : Ample y)
    (negl : ∀ r, Fare W M r) :
    sLeak x y M = 0 := by
  have u := hx.visor (ample_pure (cellO W X))
  have v := hy.visor (ample_pure (cellO W Y))
  refine le_antisymm (le_of_tendsto
    (h.sLeak_tendsto hx hy u v (tendsto_clip ..) (tendsto_clip ..)) ?_)
    (h.sLeak_nonneg hx hy)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact (sLeak_bound h.peer (negl (-r-r)) (u r) (v r)
    (clip_strip x _ hr).1 (clip_strip y _ hr).lower
    (rank_cond_one W.thermalScale X Y M)).trans (by simp)

lemma amp (W : Env ι) : Amp W where
  ample := ample_pure
  closed _ := closed_ample
  pack := Ample.pack
  gate := Ample.gate
  gateLeak hx hy g h := h.sLeak_gate g hx hy
  scalar := sLeak_scalar
  ampEasy h Z := ⟨h.amp Z, h.ampLeft Z⟩
  law h := {
    spill := h.spill_plate
    link := h.liftH_dLeak
    raw := h.sLeak_pure
    sent := fun _ _ => h.leak_zero_iff
    pack0 := fun x y _ z => h.spill_pack x y z }
  rule h _ _ hx hy := {
    nonneg := h.sLeak_nonneg hx hy
    change := fun hx' hy' => h.sLeak_change hx hx' hy hy'
    lipschitz := fun hx' hy' => h.sLeak_dist hx hx' hy hy'
    add := fun hn => h.sLeak_add hn hx hy
    mul := fun hz _ hn => h.sLeak_mul hn hx hy hz
    simultaneous := h.sLeak_shift hx hy
    seat := h.sLeak_seat
    pack := h.sLeak_pack hx hy
    packLeft := h.sLeak_packLeft hx hy
    bound := fun hr => sLeak_bound h.peer hr hx hy
    lowRank := fun hs => h.sLeak_vanish hx hy
      (fun _ hb => hs.eventually (ge_mem_nhds hb))
    negligible := h.sLeak_negligible hx hy }

omit [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] in
theorem Amplification.of_prerequisites : Stock → Amplification := by
  rintro ⟨s,w,d,p,_⟩
  exact ⟨s,w,d,amp⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
