module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DirectSums

/-!
# Bright menus

Rectangular leak tests on raw states. The support condition (`Lit`)
is one-sided: it's an approximate lower approximation except at the center,
where it's an approximate upper approximation.

Modified from `Schanuel.Disk.HolomorphicFamilies` and `Schanuel.Disk.Interpolation`, e.g. `ribbon_spill_subm`
like `subm_join`, `Gleam` like `HolGate`,
`approx_spill` like `common`, `Lit.subm_spill` like `gated`, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology
open Matrix Menu LatticeAction Metric
open scoped Kronecker

variable {ι : Type}

section
variable {w : ThermalScale ι} {X Y : ThermalReg w}

lemma ratio_amp (X Y Z : ThermalReg w) :
    w.pace.ratio (X ◇ Z).bulk (Y ◇ Z).bulk = w.pace.ratio X.bulk Y.bulk := by
  unfold Pace.ratio
  refine congrArg _ (funext fun i => ?_)
  change (X.toFrame.prod Z).dim i / (Y.toFrame.prod Z).dim i = _
  rw [Frame.dim_prod, Frame.dim_prod, mul_div_mul_right _ _ (Z.dim_pos i).ne']
  rfl

/-- Rectangular holomorphic menus. -/
structure Gleam (X Y : ThermalReg w) (M : Menu w.U → PMat Y X) : Prop where
  easy (m) : Easy X Y (M m)
  repr : ∃ f : ∀ i, ℂ → Matrix (Y i) (X i) ℂ,
    (∀ i j k, DiffContOnCl ℂ (fun z => f i z j k) (ball 0 1)) ∧
    ∀ m, ∀ᶠ i in w.U, M m i = f i (m.arg i)

lemma Gleam.const {M : PMat Y X} (h : Easy X Y M) : Gleam X Y (fun _ => M) :=
  ⟨fun _ => h, fun i _ => M i, fun _ _ _ => diffContOnCl_const,
    fun _ => Eventually.of_forall fun _ => rfl⟩

variable {M : Menu w.U → PMat Y X}

lemma Gleam.amp (hg : Gleam X Y M) (Z : ThermalReg w) :
    Gleam (X ◇ Z) (Y ◇ Z) (fun m i => M m i ⊗ₖ 1) := by
  obtain ⟨f,hf,e⟩ := hg.repr
  exact ⟨fun m => (hg.easy m).amp Z, fun i z => f i z ⊗ₖ 1,
    fun _ _ _ => (hf _ _ _).smul diffContOnCl_const,
    fun m => (e m).mono fun _ hi => by rw [hi]⟩

lemma Gleam.of_eventually {f : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (easy : ∀ m, Easy X Y (M m))
    (hf : ∀ᶠ i in w.U, ∀ j k, DiffContOnCl ℂ (fun z => f i z j k) (ball 0 1))
    (h : ∀ m, ∀ᶠ i in w.U, M m i = f i (m.arg i)) :
    Gleam X Y M := by
  classical
  refine ⟨easy, fun i => if ∀ j k, DiffContOnCl ℂ (fun z => f i z j k) (ball 0 1)
    then f i else fun _ => 0, fun i j k => ?_, fun m => ?_⟩
  · dsimp only; split
    · rename_i hi
      exact hi ..
    · exact diffContOnCl_const
  · filter_upwards [hf, h m] with i hi e
    rw [ite_eq_left hi, e]

end

variable [Sound] {W : Env ι} {X Y : ThermalReg W.thermalScale}

omit [Sound] in
private lemma spill_surj {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (M : Matrix c a ℂ) {N : Matrix c b ℂ} (p : Surj N) :
    Surj (fromCols M N) := by
  classical
  obtain ⟨R,hR⟩ := p.right
  refine Surj.of_right (N := fromRows 0 R) ?_
  rw [fromCols_mul_fromRows, hR, Matrix.mul_zero, zero_add]

-- As `Schanuel.Presentation.CellSum`, Pushes.cols.
lemma Easy.pushes_cols {f : PMat Y X} (h : Easy X Y f)
    {U V : ThermalReg W.thermalScale} {M : PMat X U} {N : PMat Y V}
    {u : Cell W U} {v : Cell W V} {x : Cell W X} {y : Cell W Y}
    (p : Pushes u x M) (q : Pushes v y N) :
    Pushes (u.plus v ((p.peer.trans h.peer).trans q.peer.symm)) (spill x y f)
      (fun i => fromCols (f i * M i) (N i)) := by
  refine ⟨(p.peer.trans h.peer).sums q.peer, fun i => spill_surj _ (q.surj i), ?_⟩
  change ((u.plus v _).plate _).push .. = _
  rw [Cell.plus_plate, h.spill_val, ← p.plate, ← q.push]
  exact eq_of_forall_ge_iff fun _ => by
    rw [Lat.push_le, Lat.arrow_cols, Lat.merge_le, Lat.push_arrow, Lat.push_le]
    rfl

section
variable {s : (ι → ℂ) → Cell W X} {t : (ι → ℂ) → Cell W Y}

lemma Easy.ribbon_spill {f : PMat Y X} (h : Easy X Y f)
    (hs : Ribbon s) (ht : Ribbon t) :
    Ribbon (fun z => spill (s z) (t z) f) := by
  obtain ⟨_,x,M,hM,p⟩ := hs
  obtain ⟨_,y,N,hN,q⟩ := ht
  have hpeer := ((p 0 (by simp)).peer.trans h.peer).trans (q 0 (by simp)).peer.symm
  refine ⟨_, x.plus y hpeer, fun i z => fromCols (f i * M i z) (N i z),
    ?_, fun z hz => h.pushes_cols (p _ hz) (q _ hz)⟩
  rintro i j (k|k) z hz
  · exact analyticAt_matrix_mul (fun _ => f i) (M i)
      (fun _ _ => analyticAt_const) (fun _ _ => hM i _ _ z hz) j k
  · exact hN i j k z hz

lemma ribbon_spill_subm (hs : Ribbon s) (ht : Ribbon t)
    {g : Menu W.U → PMat Y X} (hg : Gleam X Y g) :
    Subm (fun m => vol (spill (s m.arg) (t m.arg) (g m))) := by
  obtain ⟨_,x,M,hM,p⟩ := hs
  obtain ⟨_,y,N,hN,q⟩ := ht
  obtain ⟨f,hf,e⟩ := hg.repr
  have hpeer := ((p 0 (by simp)).peer.trans (hg.easy mid).peer).trans (q 0 (by simp)).peer.symm
  let L i z := fromCols (f i z * M i z) (N i z)
  have sur i z (hz : ‖z‖ ≤ 1) : Surj (L i z) :=
    spill_surj _ ((q (fun _ => z) (fun _ => hz)).surj i)
  refine subm_vol _ (x.plus y hpeer) ?_ sur (fun m => ?_)
  · rintro i j (k|k)
    · exact diff_mul (hf i)
        (fun _ _ => (hM i _ _).differentiableOn.diffContOnCl_ball Set.Subset.rfl) j k
    · exact (hN i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl
  · exact ((hg.easy m).pushes_cols (p _ m.norm_le) (q _ m.norm_le)).congr'
      (fun i => sur _ _ (m.norm_le i))
      ((e m).mono fun i hi => by simp only [hi, L])

end

/-! ## Transfers to lit menus -/

variable [HasCellAction] [Stabilize.{1,1}]
variable {x : Menu W.U → Cell W X} {y : Menu W.U → Cell W Y}

def Lit (x : Menu W.U → Cell W X) : Prop :=
  Supported (fun m => Stable.pure (x m))

lemma Lit.const (a : Cell W X) : Lit (fun _ => a) := Supported.const _

lemma Lit.congr {x' : Menu W.U → Cell W X} (hx : Lit x)
    (e : ∀ m, x m = x' m) : Lit x' := funext e ▸ hx

lemma Bright.lit (hx : Bright x) : Lit x := Full.suppt hx

lemma Bright.supersub (hx : Bright x) : Subm (fun m => - vol (x m)) := by
  simpa only [Stable.vol_pure] using Full.supervol hx

lemma bright_of_super (hx : Lit x) (hv : Subm (fun m => - vol (x m))) : Bright x :=
  ⟨hx, by simpa only [Stable.vol_pure]⟩

lemma Bright.const (a : Cell W X) : Bright (fun _ => a) := Full.const _

lemma Bright.congr {x' : Menu W.U → Cell W X} (hx : Bright x)
    (e : ∀ m, x m = x' m) : Bright x' := funext e ▸ hx

lemma Bright.vary (hx : Bright x) {v : Menu W.U → ℝ} (hv : Mean v) :
    Bright (fun m => shift (x m) (v m)) :=
  (Full.vary hx hv).congr (fun _ => (Stable.pure_shift ..).symm)

variable [HasInterchange]

lemma Bright.pack (hx : Bright x) (hy : Bright y) :
    Bright (fun m => x m ⊠ y m) :=
  (Full.tensor hx hy).congr (fun _ => (Stable.pure_pack ..).symm)

lemma Lit.common (hx : Lit x) (hy : Lit y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B),
      Approx (fun m => Stable.pure (x m ⊠ b)) ε ∧
      Approx (fun m => Stable.pure (y m ⊠ b)) ε := by
  obtain ⟨C,c,h⟩ := hx _ hε
  obtain ⟨D,d,k⟩ := hy _ hε
  refine ⟨_, c ⊠ d, ?_, ?_⟩
  · simpa -index only [run_assoc, Stable.pure_pack] using (h.pad d).gate assocG
  · simpa -index only [run_seq, run_assoc, run_par, run_id, run_swap, Stable.pure_pack] using
      (k.pad c).gate (assocG ⨟ idG ⨷ swapG)

private lemma approx_spill (hx : Lit x) (hy : Lit y)
    {g : Menu W.U → PMat Y X} (hg : ∀ m, Easy X Y (g m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B)
      (s : (ι → ℂ) → Cell W (X ◇ B)) (t : (ι → ℂ) → Cell W (Y ◇ B)),
      Ribbon s ∧ Ribbon t ∧
      let u m := spill (x m) (y m) (g m) ⊠ b
      let r m := spill (s m.arg) (t m.arg) (fun i => g m i ⊗ₖ 1)
      gap (u mid) (r mid) ≤ ε ∧ ∀ z, gap (r (edge z)) (u (edge z)) ≤ ε := by
  have hr : 0 < W.ratio X.bulk Y.bulk := (hg mid).peer.ratio_pos
  obtain ⟨δ,hδ,d⟩ := exists_pos_mul_lt hε (W.ratio X.bulk Y.bulk + 1)
  have step {a b : ℝ} (ha : a ≤ δ) (hb : b ≤ δ) :
      W.ratio X.bulk Y.bulk * a + b ≤ ε := by
    apply (add_le_add (mul_le_mul_of_nonneg_left ha hr.le) hb).trans
    linarith
  obtain ⟨B,b,⟨s,hs,h,k⟩,t,ht,h',k'⟩ := hx.common hy hδ
  simp only [Stable.gap_pure] at h k h' k'
  have e : W.ratio (X ◇ B).bulk (Y ◇ B).bulk = _ := ratio_amp X Y B
  dsimp only
  refine ⟨B, b, s, t, hs, ht, ?_, fun z => ?_⟩
  · rw [← (hg _).spill_pack]
    apply (((hg _).amp B).gap_spill ..).trans
    rw [e]
    exact step h h'
  · rw [← (hg _).spill_pack]
    apply (((hg _).amp B).gap_spill ..).trans
    rw [e]
    exact step (k z) (k' z)

lemma Lit.spilled (hx : Lit x) (hy : Lit y) {M : PMat Y X} (h : Easy X Y M) :
    Lit (fun m => spill (x m) (y m) M) := by
  intro ε hε
  obtain ⟨B,b,s,t,hs,ht,k,k'⟩ := approx_spill hx hy (fun _ => h) hε
  refine ⟨B,b,_, (h.amp B).ribbon_spill hs ht, ?_, fun z => ?_⟩
  · simp only [← Stable.pure_pack, Stable.gap_pure]
    exact k
  · simp only [← Stable.pure_pack, Stable.gap_pure]
    exact k' z

variable {g : Menu W.U → PMat Y X}

lemma Lit.subm_spill (hx : Lit x) (hy : Lit y) (hg : Gleam X Y g) :
    Subm (fun m => vol (spill (x m) (y m) (g m))) := by
  refine Subm.approx fun ε hε => ?_
  obtain ⟨B,b,s,t,hs,ht,k,k'⟩ := approx_spill hx hy hg.easy hε
  dsimp only at k k'
  refine ⟨_, (ribbon_spill_subm hs ht (hg.amp B)).add (Subm.const (- vol b)), ?_, fun z => ?_⟩
  · have d := (vol_sub_le_gap ..).trans k
    rw [vol_pack] at d
    linarith
  · have d := (vol_sub_le_gap ..).trans (k' z)
    rw [vol_pack] at d
    linarith

lemma Lit.subm_leak (hx : Lit x) (hy : Bright y) (hg : Gleam X Y g) :
    Subm (fun m => leak (x m) (y m) (g m)) :=
  (hx.subm_spill hy.lit hg).add hy.supersub

lemma Bright.subm_leak (hx : Bright x) (hy : Bright y) (hg : Gleam X Y g) :
    Subm (fun m => leak (x m) (y m) (g m)) :=
  hx.lit.subm_leak hy hg

/-! ## Splicing -/

variable {J : Type} [Fintype J]

section
variable {A : J → ThermalReg W.thermalScale} {n : ∀ j, PMat Y (A j)}
  {a : ∀ j, Menu W.U → Cell W (A j)}

lemma Cleave.lit_splice (h : Cleave Y A n) (ha : ∀ j, Lit (a j))
    (lo : ∀ j, ∃ z, ∀ m, z ≤ a j m) :
    Lit (fun m => splice Y (fun j => a j m) n) := by
  choose z hz using lo
  refine alter (fun b => Lit (fun m => splice Y (fun j => b j m) n))
    (a := fun j _ => z j) (b := a) (Lit.const (splice Y z n)) ?_
  intro j u v eu ev f hu
  have hv : Lit (v j) := by rw [ev]; exact ha j
  refine (hv.spilled hu (h.easy j)).congr fun m => ?_
  refine (h.splicing (fun k => u k m)).rise_unique (h.splicing (fun k => v k m)) j ?_
    (fun k nk => congrFun (f k nk) m)
  rw [eu, ev]
  exact hz j m

-- As Menu, Subm.tsum.
omit [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] in
lemma subm_sum {U : Ultrafilter ι} {β : Type*} {f : Menu U → β → ℝ}
    (hf : ∀ j, Subm (fun m => f m j)) (s : Finset β) :
    Subm (fun m => ∑ j ∈ s, f m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Subm.const (U := U) 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j).add ih

lemma Cleave.bright_splice (h : Cleave Y A n) (ha : ∀ j, Bright (a j))
    (lo : ∀ j, ∃ z, ∀ m, z ≤ a j m) :
    Bright (fun m => splice Y (fun j => a j m) n) := by
  refine bright_of_super (h.lit_splice (fun j => (ha j).lit) lo) ?_
  simp only [(h.splicing _).vol_eq, ← Finset.sum_neg_distrib, mass, ← mul_neg]
  exact subm_sum (fun j => (ha j).supersub.mul (h.peer j).ratio_pos) _

end

variable [DecidableEq J] [Nonempty J]

lemma bright_film (D : ThermalReg W.thermalScale) {a : J → Menu W.U → Cell W X}
    (ha : ∀ j, Bright (a j)) (lo : ∀ j, ∃ z, ∀ m, z ≤ a j m) :
    Bright (fun m => film D (fun j => a j m)) := by
  refine (cleave_striplet ..).bright_splice
    (fun j => (ha j).pack (Bright.const (cellO W D))) (fun j => ?_)
  obtain ⟨z,hz⟩ := lo j
  exact ⟨_, fun m => le_pack (hz m) le_rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
