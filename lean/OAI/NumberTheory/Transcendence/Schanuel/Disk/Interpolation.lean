module

public import OAI.NumberTheory.Transcendence.Schanuel.Disk.HolomorphicFamilies
public import OAI.NumberTheory.Transcendence.Schanuel.Disk.System
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Support
import OAI.NumberTheory.Transcendence.Schanuel.Window.Average
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Retraction
import OAI.Analysis.Harmonic.Composition

/-!
# Disk interpolation for Schanuel

This file proves the existence of a stabilized disk interpolation system.

* Supports; joint comparison; full menus and W structure.
* Construction from "seeds": crossing and splitting.
* Restriction and disk support result.
* Seeds from windows; conclusion.
-/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

open CAT

/-- Squared distance control with errors in strip bases. -/
theorem sq_le {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] [Space X]
    {x y a b : X} {L : ℝ} (h : Strip x a L) (k : Strip y b L) :
    dist x y ^ 2 ≤ 4 * L * (gap x y + gap y x) + dist a b ^ 2 := by
  have h₁ := h.sq_sub y x
  have h₂ := k.sq_sub x y
  rw [dist_self, dist_comm y x] at h₁
  rw [dist_self] at h₂
  have h₃ := cross_le x y a b
  unfold cross at h₃
  linarith [sq_nonneg (dist x y - dist a b)]

section

open Menu Presentation Circuit

variable {ι : Type} [Sound] {W : Env ι}
variable {A B : ThermalReg W.thermalScale}
local notation "𝔻" => closedBall (0 : ℂ) 1

open LatticeAction
variable [HasCellAction] [Stabilize.{1,1}]
local notation "St" => Stable (Cell W)
local notation "𝕄" => Menu W.U
-- Avoid using `St`, `𝕄` in `variable` binders (hygiene)

section

/-!
## Supported menus

One-sided approximate support by ribbons, allowing stabilization, and
comparison principles.
-/

variable {x y : Menu W.U → Stable (Cell W) A} {ε δ : ℝ}

/-- Direct approximation, not yet allowing spectators. -/
def Approx (x : 𝕄 → St A) (ε : ℝ) : Prop :=
  ∃ s : (ι → ℂ) → Cell W A, Ribbon s ∧
    gap (x mid) (Stable.pure (s 0)) ≤ ε ∧
    ∀ z, gap (Stable.pure (s (edge z : 𝕄).arg)) (x (edge z)) ≤ ε

theorem Ribbon.approx {s : (ι → ℂ) → Cell W A} (hs : Ribbon s) (hε : 0 ≤ ε) :
    Approx (fun m => Stable.pure (s m.arg)) ε :=
  ⟨s,hs,by simpa, fun z => by simpa⟩

namespace Approx

theorem gate (hx : Approx x ε) (g : A ⇝ B) :
    Approx (fun m => run g (x m)) ε := by
  obtain ⟨s,hs,h,k⟩ := hx
  refine ⟨_, hs.gate g, ?_, fun z => ?_⟩
  · rwa [Stable.pure_run, gap_run]
  · rw [Stable.pure_run, gap_run]
    apply k

theorem tensor [HasInterchange] (hx : Approx x ε)
    {u : 𝕄 → St B} (hu : Approx u δ) :
    Approx (fun m => x m ⊠ u m) (ε + δ) := by
  obtain ⟨s,hs,h,k⟩ := hx
  obtain ⟨t,ht,h',k'⟩ := hu
  refine ⟨_, hs.tensor ht, ?_, fun z => ?_⟩
  · rw [Stable.pure_pack]
    exact (gap_pack_le ..).trans (add_le_add h h')
  · rw [Stable.pure_pack]
    exact (gap_pack_le ..).trans (add_le_add (k z) (k' z))

theorem pad [HasInterchange] (hx : Approx x ε) (b : Cell W B) :
    Approx (fun m => x m ⊠ Stable.pure b) ε := by
  simpa only [add_zero] using hx.tensor ((Ribbon.const b).approx le_rfl)

theorem vary (hx : Approx x ε)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f 𝔻) :
    Approx (fun m => shift (x m) (f m.loc).re) ε := by
  obtain ⟨s,hs,h,k⟩ := hx
  refine ⟨_, hs.vary hf, ?_, fun z => ?_⟩
  · dsimp only
    rw [Stable.pure_shift, ← mid.tendsto_loc.limUnder_eq, arg_mid, gap_shift]
    exact h
  · rw [Stable.pure_shift, (edge z).tendsto_loc.limUnder_eq, gap_shift]
    exact k z

end Approx

/-- One-sided approximation after stabilization. -/
def Supported (x : 𝕄 → St A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : ThermalReg W.thermalScale) (b : Cell W B),
    Approx (fun m => x m ⊠ Stable.pure b) ε

theorem Ribbon.supported [HasInterchange] {s : (ι → ℂ) → Cell W A} (hs : Ribbon s) :
    Supported (fun m => Stable.pure (s m.arg)) :=
  fun _ hε => ⟨_, vac, (hs.approx hε.le).pad vac⟩

namespace Supported

theorem const (a : St A) : Supported (fun _ => a) := by
  intro ε hε
  obtain ⟨B,b,t,h⟩ := Stable.dense a hε
  exact ⟨B,b,_, Ribbon.const t, (gap_le_dist ..).trans h.le, fun _ =>
    (gap_le_dist ..).trans ((dist_comm ..).trans_le h.le)⟩

theorem limit (h : ∀ ε : ℝ, 0 < ε → ∃ y : 𝕄 → St A,
    Supported y ∧ ∀ m, dist (x m) (y m) ≤ ε) : Supported x := by
  intro ε hε
  obtain ⟨y,hy,d⟩ := h _ (half_pos hε)
  obtain ⟨B,b,s,hs,hc,he⟩ := hy _ (half_pos hε)
  refine ⟨B,b,s,hs, ?_, fun z => ?_⟩
  · apply (gap_triangle _ (y mid ⊠ Stable.pure b) _).trans
    rw [gap_pack_right]
    exact (add_le_add ((gap_le_dist ..).trans (d mid)) hc).trans (by simp)
  · apply (gap_triangle _ (y (edge z) ⊠ Stable.pure b) _).trans
    rw [gap_pack_right]
    have d' := (dist_comm ..).trans_le (d (edge z))
    exact (add_le_add (he z) ((gap_le_dist ..).trans d')).trans (by simp)

theorem gate (hx : Supported x) (g : A ⇝ B) :
    Supported (fun m => run g (x m)) := by
  intro ε hε
  obtain ⟨C,c,h⟩ := hx _ hε
  refine ⟨C,c,?_⟩
  simpa -index only [run_par, run_id] using h.gate (g ⨷ idG)

theorem tensor [HasInterchange] (hx : Supported x)
    {u : 𝕄 → St B} (hu : Supported u) :
    Supported (fun m => x m ⊠ u m) := by
  intro ε hε
  obtain ⟨C,c,h⟩ := hx _ (half_pos hε)
  obtain ⟨D,d,k⟩ := hu _ (half_pos hε)
  refine ⟨_, c ⊠ d, ?_⟩
  simpa -index only [Stable.pure_pack, run_seq, run_assoc, run_par, run_id,
    run_inv_assoc, run_swap, add_halves] using
    (h.tensor k).gate (assocG ⨟ idG ⨷ (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) ⨟ invG assocG)

theorem vary (hx : Supported x) {v : 𝕄 → ℝ} (hv : Mean v) :
    Supported (fun m => shift (x m) (v m)) := by
  refine limit fun δ hδ => ?_
  obtain ⟨f,hf,k⟩ := hv.exists_analytic hδ
  refine ⟨fun m => shift (x m) (f m.loc).re, fun ε hε => ?_, fun m => ?_⟩
  · obtain ⟨B,b,h⟩ := hx _ hε
    refine ⟨B,b,?_⟩
    simpa only [shift_pack] using h.vary hf
  · rw [dist_comm, dist_shift_left]
    exact k m

variable [HasInterchange]

/-- Simultaneous approximation with the same spectator. -/
theorem common (hx : Supported x) (hy : Supported y) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B),
      Approx (fun m => x m ⊠ Stable.pure b) ε ∧
      Approx (fun m => y m ⊠ Stable.pure b) ε := by
  obtain ⟨C,c,h⟩ := hx _ hε
  obtain ⟨D,d,k⟩ := hy _ hε
  refine ⟨_, c ⊠ d, ?_, ?_⟩
  · simpa -index only [run_assoc, Stable.pure_pack] using (h.pad d).gate assocG
  · simpa -index only [run_seq, run_assoc, run_par, run_id, run_swap, Stable.pure_pack] using
      (k.pad c).gate (assocG ⨟ idG ⨷ swapG)

omit [HasInterchange] in
private theorem step (g : A ⇝ A) {a b c d : St A}
    (h : gap a c ≤ ε / 2) (k : gap b d ≤ ε / 2) :
    vol (run g a ⊔ b) - vol (run g c ⊔ d) ≤ ε := by
  refine (vol_sub_le_gap ..).trans ((gap_sup_le ..).trans ?_)
  rw [gap_run]
  exact (add_le_add h k).trans_eq (add_halves ε)

/-- Fundamental submean comparison for joins, allowing gauges. -/
theorem gated (hx : Supported x) (hy : Supported y)
    {g : 𝕄 → (A ⇝ A)} (hg : HolGate (X := A) g) :
    Subm (fun m => vol (run (g m) (x m) ⊔ y m)) := by
  refine Subm.approx fun ε hε => ?_
  obtain ⟨B,b,⟨s,hs,h,k⟩,t,ht,h',k'⟩ := hx.common hy (half_pos hε)
  refine ⟨_, (hs.subm_join ht (hg.par_id B)).add (Subm.const (- vol b)), ?_, fun z => ?_⟩
  · have d := step (g mid ⨷ idG) h h'
    rw [run_par, run_id, ← sup_pack, vol_pack, ← Stable.pure_run,
      ← Stable.pure_sup, Stable.vol_pure, Stable.vol_pure] at d
    dsimp only [arg_mid]
    linarith
  · have d := step (g (edge z) ⨷ idG) (k z) (k' z)
    rw [run_par, run_id, ← sup_pack, vol_pack, ← Stable.pure_run,
      ← Stable.pure_sup, Stable.vol_pure, Stable.vol_pure] at d
    linarith

theorem join (hx : Supported x) (hy : Supported y) :
    Subm (fun m => vol (x m ⊔ y m)) :=
  (hx.gated hy (HolGate.const idG)).congr fun _ => by rw [run_id]

theorem volume (hx : Supported x) :
    Subm (fun m => vol (x m)) :=
  (hx.join hx).congr fun _ => by rw [sup_idem]

end Supported

/-- Supported menus with negative volume also in the submean cone. -/
structure Full (x : 𝕄 → St A) : Prop where
  suppt : Supported x
  supervol : Subm (fun m => - vol (x m))

namespace Full

theorem congr (hx : Full x) (h : ∀ m, x m = y m) : Full y :=
  (funext h : x = y) ▸ hx

theorem const (a : St A) : Full (fun _ => a) :=
  ⟨Supported.const a, Subm.const _⟩

theorem gate (hx : Full x) (g : A ⇝ B) : Full (fun m => run g (x m)) :=
  ⟨hx.suppt.gate g, by simpa only [vol_run] using hx.supervol⟩

theorem vary (hx : Full x) {v : 𝕄 → ℝ} (hv : Mean v) :
    Full (fun m => shift (x m) (v m)) :=
  ⟨hx.suppt.vary hv, by simpa only [vol_shift, neg_add] using hx.supervol.add hv.neg.subm⟩

theorem limit (h : ∀ ε : ℝ, 0 < ε → ∃ y : 𝕄 → St A,
    Full y ∧ ∀ m, dist (x m) (y m) ≤ ε) : Full x := by
  constructor
  · refine Supported.limit fun ε hε => ?_
    obtain ⟨y,hy,d⟩ := h _ hε
    exact ⟨y,hy.suppt,d⟩
  · refine Subm.approx fun ε hε => ?_
    obtain ⟨y,hy,d⟩ := h _ hε
    refine ⟨_,hy.supervol, ?_, fun z => ?_⟩
    · linarith [(vol_sub_le_gap ..).trans ((gap_le_dist ..).trans
        ((dist_comm ..).trans_le (d mid)))]
    · linarith [(vol_sub_le_gap ..).trans ((gap_le_dist ..).trans (d (edge z)))]

variable [HasInterchange]

theorem tensor (hx : Full x) {u : 𝕄 → St B} (hu : Full u) :
    Full (fun m => x m ⊠ u m) :=
  ⟨hx.suppt.tensor hu.suppt, by simpa only [vol_pack, neg_add] using hx.supervol.add hu.supervol⟩

theorem gap_to (hy : Full y) (hx : Supported x) : Subm (fun m => gap (x m) (y m)) :=
  (hx.join hy.suppt).add hy.supervol

theorem mono (hy : Full y) (hx : Supported x)
    (h : ∀ z, x (edge z) ≤ y (edge z)) : x mid ≤ y mid :=
  gap_eq_zero.mp (le_antisymm
    ((hy.gap_to hx).le_const (fun z => (gap_eq_zero.mpr (h z)).le))
    (gap_nonneg ..))

theorem unique (hx : Full x) (hy : Full y)
    (h : ∀ z, x (edge z) = y (edge z)) : x mid = y mid :=
  le_antisymm (hy.mono hx.suppt (fun z => (h z).le))
    (hx.mono hy.suppt (fun z => (h z).ge))

theorem tests (hx : Full x) (hy : Full y)
    {g : 𝕄 → (A ⇝ A)} (hg : HolGate (X := A) g) :
    Tested (fun m => run (g m) (x m)) y ∧ Tested y (fun m => run (g m) (x m)) := by
  constructor
  · intro v hv
    have hk := hx.vary hv
    refine ((hk.suppt.gated hy.suppt hg).add hk.supervol).congr (fun m => ?_)
    rw [call, gap, ← run_shift, vol_run, sup_comm]
    rfl
  · intro v hv
    have hk := hy.vary hv
    exact (hx.suppt.gated hk.suppt hg).add hk.supervol

theorem tested (hx : Full x) (hy : Full y) : Tested x y := by
  simpa -index only [run_id] using (hx.tests hy (HolGate.const idG)).1

theorem dist_le (hx : Full x) (hy : Full y) {c : ℝ}
    (h : ∀ z, dist (x (edge z)) (y (edge z)) ≤ c) :
    dist (x mid) (y mid) ≤ c :=
  (hx.tested hy).dist_le (hy.tested hx) (Mean.const c) h

end Full

/-! ## Constructing W centers from fullness -/

variable [HasInterchange]

/-- Existence of full menus suffices on a dense family of loops. -/
theorem isClosed_full :
    IsClosed {u : C(Circle, St A) | ∃ a, Full (plate a u)} := by
  refine IsSeqClosed.isClosed ?_
  intro u v hu hv
  change ∀ n, ∃ a, Full (plate a (u n)) at hu
  choose a ha using hu
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq _ hε
    exact ⟨n,fun i hi j hj => lt_of_le_of_lt ((ha i).dist_le (ha j)
      (fun _ => ContinuousMap.dist_apply_le_dist _)) (hn i hi j hj)⟩
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, Full.limit fun ε hε => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp hv _ hε).and
    (Metric.tendsto_nhds.mp hb _ hε)).exists
  refine ⟨_, ha n, ?_⟩
  rintro (_|z) <;> rw [dist_comm]
  · exact h₂.le
  · exact (ContinuousMap.dist_apply_le_dist _).trans h₁.le

/-- W centers give full menus. -/
class Ripe (W : Env ι) [∀ A, WSpace (Stable (Cell W) A)] : Prop where
  full_center {A : ThermalReg W.thermalScale} (u : C(Circle, Stable (Cell W) A)) :
    Full (plate (wCenter u) u)

export Ripe (full_center)

theorem exists_ripe
    (H : ∀ (A : ThermalReg W.thermalScale) (u : C(Circle, St A)), ∃ a, Full (plate a u)) :
    ∃ _ : ∀ A, WSpace (St A), Ripe W := by
  choose c hc using H
  let : ∀ A, WSpace (St A) := fun A => {
    wCenter := c A
    wCenter_const := fun x =>
      (hc _ _).unique (Full.const x) (fun _ => rfl)
    dist_wCenter_le := fun u v =>
      ((hc A u).tested (hc A v)).dist_le_integral ((hc A v).tested (hc A u))
        (u.continuous.dist v.continuous) (fun _ => le_rfl)
  }
  exact ⟨inferInstance, ⟨fun u => hc _ u⟩⟩

variable [∀ A, WSpace (Stable (Cell W) A)] [Ripe W]

theorem wOrder : WOrder (St A) where
  wCenter_mono {u v} h :=
    (full_center v).mono (full_center u).suppt (fun _ => h _)

theorem wet : PreservesInterpolation St where
  wMap_run g :=
    ⟨by fun_prop, fun u v h => ((full_center u).gate g).unique (full_center v) (fun _ => h _)⟩
  wMap_pack :=
    ⟨continuous_pack, fun u v w h =>
      ((full_center u).tensor (full_center v)).unique (full_center w) (fun _ => h _)⟩

theorem gauge : Gauge St where
  major {A} f hf g hg u v c h := by
    have hg' : HolGate (X := A) (fun m => g m.arg) := by
      refine HolGate.of_eventually hf (fun m => hg m.arg ?_)
      cases m with
      | mid => exact .inl rfl
      | edge z => exact .inr (fun i => Circle.norm_coe _)
    obtain ⟨h₁,h₂⟩ := (full_center u).tests (full_center v) hg'
    exact h₁.dist_le_integral h₂ c.continuous fun z => h z _ (tendsto_st ..)

end

section

/-!
## Existence of full centers from seeds

Center convergence by crossing and testing for splitting.
-/

def script (u : C(Circle, St A)) : 𝕄 → ℝ :=
  meanPlate W.U (fun z => vol (u z))

theorem script_mean (u : C(Circle, St A)) : Mean (script u) :=
  mean_mk (continuous_vol.comp u.continuous)

/-- A seed for a stable loop. The loop is intended to be bounded by shifts
±`L` from `a`. Three requirements: strip control with nearby base, boundary
constraint, center volume. -/
structure Seed (u : C(Circle, St A)) (a : St A) (L ε : ℝ) where
  B : ThermalReg W.thermalScale
  b : Cell W B
  pad : Pad W (A ◇ B)
  F : Cell W (A ◇ B)
  close : dist (Stable.pure F) (a ⊠ Stable.pure b) ≤ ε
  bounded (z) : (∀ i, ‖z i‖ ≤ 1) → Strip (pad z) F (2 * L)
  bound (z) : gap (Stable.pure (pad (edge z : 𝕄).arg)) (u (st W.U z) ⊠ Stable.pure b) ≤ ε
  volume : script u mid + vol b ≤ vol (pad 0) + ε

/-- Seed existence hypothesis. -/
class Seeds (W : Env ι) : Prop where
  seeds {A : ThermalReg W.thermalScale} (u : C(Circle, Stable (Cell W) A)) (a : Stable (Cell W) A)
    {L ε : ℝ} (hL : 1 ≤ L) (hu : ∀ z, Strip (u z) a L) (hε : 0 < ε) :
    Nonempty (Seed u a L ε)

variable {u : C(Circle, Stable (Cell W) A)} {a : Stable (Cell W) A} {L ε δ : ℝ}

namespace Seed

variable (s : Seed u a L ε) (t : Seed u a L δ)

/-- Cross error modulus. -/
def err (L d : ℝ) := Real.sqrt (24 * L * d + d ^ 2)

private abbrev b' : St s.B := Stable.pure s.b
private abbrev val (m : 𝕄) : St (A ◇ s.B) := Stable.pure (s.pad m.arg)
private abbrev base : St (A ◇ s.B) := Stable.pure s.F

private theorem vol_le : script u mid + vol s.b' ≤ vol (s.val mid) + ε := by
  simpa only [b', val, arg_mid, Stable.vol_pure] using s.volume

private theorem strip : Strip (s.val mid) s.base (2 * L) :=
  (Stable.strip_pure ..).mpr (s.bounded _ mid.norm_le)

private def wake : ((A ◇ t.B) ◇ s.B) ⇝ ((A ◇ s.B) ◇ t.B) :=
  assocG ⨟ (idG ⨷ swapG) ⨟ invG assocG

private theorem wake_apply (x : St A) :
    run (s.wake t) ((x ⊠ t.b') ⊠ s.b') = (x ⊠ s.b') ⊠ t.b' := by
  rw [wake, run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_inv_assoc]

private theorem split_result :
    ∃ p : St A, dist (s.val mid) (p ⊠ s.b') ≤
      dist (s.val mid ⊠ s.b') (run (s.wake s) (s.val mid ⊠ s.b')) :=
  Saturated.split _ _

@[no_expose] def point : St A := s.split_result.choose

variable [HasInterchange]

private theorem supported : Supported s.val :=
  s.pad.ribbon.supported

private theorem budget :
    vol ((s.val mid ⊠ t.b') ⊔ run (s.wake t) (t.val mid ⊠ s.b')) ≤
      script u mid + (vol s.b' + vol t.b' + ε + δ) := by
  have h := s.supported.tensor (Supported.const t.b')
  have k := (t.supported.tensor (Supported.const s.b')).gate (s.wake t)
  refine (h.join k).le ((script_mean u).add (Mean.const _)) fun z => ?_
  have one :
      gap (s.val (edge z) ⊠ t.b') ((u (st W.U z) ⊠ s.b') ⊠ t.b') ≤ ε := by
    rw [gap_pack_right]
    exact s.bound z
  have two :
      gap (run (s.wake t) (t.val (edge z) ⊠ s.b')) ((u (st W.U z) ⊠ s.b') ⊠ t.b') ≤ δ := by
    rw [← wake_apply, gap_run, gap_pack_right]
    exact t.bound z
  have hle := (vol_sub_le_gap ..).trans ((gap_sup_le ..).trans (add_le_add one two))
  rw [sup_idem, vol_pack, vol_pack] at hle
  rw [script, meanPlate, plate_edge]
  linarith only [hle]

/-- Cross the seeds: pad with the other's spectator and align the registers.
Center distance is small because join volume is sub and both seeds use up
its budget. -/
private theorem comparison (hL : 1 ≤ L) :
    dist (s.val mid ⊠ t.b') (run (s.wake t) (t.val mid ⊠ s.b')) ≤ err L (ε + δ) := by
  have bases :
      dist (s.base ⊠ t.b') (run (s.wake t) (t.base ⊠ s.b')) ≤ ε + δ := by
    apply (dist_triangle _ ((a ⊠ s.b') ⊠ t.b') _).trans
    rw [dist_pack_right, ← wake_apply, dist_run, dist_pack_right, dist_comm _ t.base]
    exact add_le_add s.close t.close
  have gaps :
      gap (s.val mid ⊠ t.b') (run (s.wake t) (t.val mid ⊠ s.b')) +
      gap (run (s.wake t) (t.val mid ⊠ s.b')) (s.val mid ⊠ t.b') ≤ 3 * (ε + δ) := by
    rw [gap, gap, sup_comm (run ..), vol_run, vol_pack, vol_pack]
    linarith only [s.budget t, s.vol_le, t.vol_le]
  refine Real.le_sqrt_of_sq_le ((sq_le ((strip_pack_right ..).mpr s.strip)
    ((strip_run ..).mpr ((strip_pack_right ..).mpr t.strip))).trans ?_)
  rw [show 24 * L * (ε + δ) = 4 * (2 * L) * (3 * (ε + δ)) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left gaps (by linarith))
    (pow_le_pow_left₀ dist_nonneg bases _)

/-- Split by crossing a seed with itself. -/
private theorem split (hL : 1 ≤ L) :
    dist (s.val mid) (s.point ⊠ s.b') ≤ err L (ε + ε) :=
  s.split_result.choose_spec.trans (s.comparison s hL)

theorem dist_point (hL : 1 ≤ L) :
    dist s.point t.point ≤ err L (ε + ε) + err L (ε + δ) + err L (δ + δ) := by
  rw [← dist_pack_right _ _ s.b', ← dist_pack_right _ _ t.b']
  apply (dist_triangle4 _ (s.val mid ⊠ t.b') (run (s.wake t) (t.val mid ⊠ s.b')) _).trans
  refine add_le_add (add_le_add ?_ (s.comparison t hL)) ?_
  · rw [dist_pack_right, dist_comm]
    exact s.split hL
  · rw [← wake_apply, dist_run, dist_pack_right]
    exact t.split hL

variable {e : ℕ → ℝ}

omit [HasInterchange] [Sound] [HasCellAction] [Stabilize] in
private theorem err_limit {α : Type} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => err L (f i + g i)) l (𝓝 0) := by
  have hc : Continuous (err L) := by unfold err; fun_prop
  simpa [Function.comp_def, err] using (hc.tendsto _).comp (hf.add hg)

theorem cauchy (hL : 1 ≤ L) (seeds : ∀ n, Seed u a L (e n))
    (he : Tendsto e atTop (𝓝 0)) :
    CauchySeq (fun n => (seeds n).point) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_point _ _ hL) ?_
  have h := he.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have k := he.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  simpa using ((err_limit (L := L) h h).add (err_limit (L := L) h k)).add
    (err_limit (L := L) k k)

/-- Take a Cauchy limit in the *original* register. The seeds already
witness support, and also yield fullness by the lower volume bounds. -/
theorem exists_full (hL : 1 ≤ L) (seeds : ∀ n, Seed u a L (e n))
    (he : Tendsto e atTop (𝓝 0)) :
    ∃ p, Full (plate p u) := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (cauchy hL seeds he)
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ n, e n ≤ ε ∧ dist ((seeds n).val mid) (p ⊠ (seeds n).b') ≤ ε := by
    have h := err_limit (L := L) he he
    obtain ⟨n,h₁,h₂,h₃⟩ := ((he.eventually (ge_mem_nhds hε)).and
      ((h.eventually (ge_mem_nhds (half_pos hε))).and
        (Metric.tendsto_nhds.mp hp _ (half_pos hε)))).exists
    refine ⟨n,h₁,(dist_triangle _ ((seeds n).point ⊠ (seeds n).b') _).trans ?_⟩
    rw [dist_pack_right]
    exact (add_le_add (((seeds n).split hL).trans h₂) h₃.le).trans_eq (add_halves ε)
  refine ⟨p, fun ε hε => ?_, Subm.approx fun ε hε => ?_⟩
  · obtain ⟨n,h₁,h₂⟩ := small ε hε
    exact ⟨_,(seeds n).b,_,(seeds n).pad.ribbon,
      (gap_le_dist ..).trans ((dist_comm ..).trans_le h₂),
      fun z => ((seeds n).bound z).trans h₁⟩
  · obtain ⟨n,h₁,h₂⟩ := small _ (half_pos hε)
    refine ⟨_, (script_mean u).neg.subm, ?_, fun _ => le_add_of_nonneg_right hε.le⟩
    have h := (vol_sub_le_gap ..).trans ((gap_le_dist ..).trans h₂)
    rw [vol_pack] at h
    simp only [plate_mid]
    linarith only [h,h₁,(seeds n).vol_le]

end Seed

theorem ripe [HasInterchange] [Seeds W] :
    ∃ _ : ∀ A, WSpace (St A), Ripe W := by
  refine exists_ripe fun A u => ?_
  refine closure_minimal ?_ isClosed_full (dense_strip_loops (u 1) u)
  rintro v ⟨L,-,hv⟩
  obtain ⟨e,-,he,h⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hL := le_max_left 1 L
  exact Seed.exists_full hL (fun n => (Seeds.seeds v (u 1) hL
    (fun z => (hv z).mono (le_max_right ..)) (he n)).some) h

end

/-!
## Disk restrictions

Supports extend to the interior by comparison on the boundary. This gives
the disk law, since filled volume already does harmonic interpolation.
We also obtain the one-sided distance comparison with volume defect for K.4.
-/

local notation "𝕓" => ball (0 : ℂ) 1

variable [HasInterchange]

section
variable [∀ A, WSpace (Stable (Cell W) A)] [Ripe W]
variable (u : C(Circle, Stable (Cell W) A))
variable {s : (ι → ℂ) → Cell W (A ◇ B)}

section
variable (b : Stable (Cell W) B) (hs : Ribbon s) {ε : ℝ}
variable (h : ∀ z, gap (Stable.pure (s (edge z : Menu W.U).arg)) (u (st W.U z) ⊠ b) ≤ ε)
include hs h

private theorem interior_aux (w : ι → ℂ) (hw : ∀ i, w i ∈ 𝕓)
    {ζ} (hζ : ζ ∈ 𝕓) (k : Tendsto w W.U (𝓝 ζ)) :
    gap (Stable.pure (s w)) (fill u ζ ⊠ b) ≤ ε := by
  have t := (hs.comp (fun i => discMove.analytic (hw i))
    (fun i => discMove.maps_closedBall (hw i))).supported
  let v := u.comp (discMove.circle ζ hζ)
  have sub := ((full_center v).tensor (Full.const b)).gap_to t
  rw [fill_eq hζ, show w = fun i => discMove (w i) 0 by simp]
  refine sub.le_const fun z => ?_
  let z' (i) := discMove.circle _ (hw i) (z i)
  have kw : Tendsto (fun i => (⟨w i,hw i⟩ : 𝕓)) W.U (𝓝 ⟨ζ,hζ⟩) :=
    tendsto_subtype_rng.mpr k
  have hz' : Tendsto z' W.U (𝓝 (discMove.circle ζ hζ (st W.U z))) :=
    ((discMove.continuous_circle.tendsto _).comp kw).eval (tendsto_st ..)
  have hm := h z'
  rw [tendsto_nhds_unique (tendsto_st ..) hz'] at hm
  exact hm

/-- If a ribbon is approximately below a stable loop with spectator,
it stays so for any coordinate family converging to an interior point. -/
theorem gap_fill_le (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    {ζ} (hζ : ζ ∈ 𝕓) (k : Tendsto w W.U (𝓝 ζ)) :
    gap (Stable.pure (s w)) (fill u ζ ⊠ b) ≤ ε := by
  classical
  let v i := if w i ∈ 𝕓 then w i else ζ
  have e : w =ᶠ[W.U] v :=
    (k.eventually (isOpen_ball.mem_nhds hζ)).mono fun i hi => (ite_eq_left hi).symm
  have hv i : v i ∈ 𝕓 := by unfold v; split <;> assumption
  rw [hs.eq_of_eventuallyEq hw (fun i => (mem_ball_zero_iff.mp (hv i)).le) e]
  exact interior_aux u b hs h v hv hζ (k.congr' e)

end

omit [HasInterchange] in
/-- Obtain approximate support for evaluation at a given point,
by a change of center. -/
theorem support_fill {a} (ha : a ∈ 𝕓) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (s : (ι → ℂ) → Cell W (A ◇ B)),
      Ribbon s ∧
      gap (fill u a ⊠ Stable.pure b) (Stable.pure (s (fun _ => a))) ≤ ε ∧
      ∀ z, gap (Stable.pure (s (edge z : 𝕄).arg)) (u (st W.U z) ⊠ Stable.pure b) ≤ ε := by
  let v := u.comp (discMove.circle a ha)
  obtain ⟨B,b,t,ht,h,k⟩ := (full_center v).suppt _ hε
  have hn : -a ∈ 𝕓 := by simpa using ha
  refine ⟨B,b,_, ht.comp (fun _ => discMove.analytic hn)
    (fun _ => discMove.maps_closedBall hn), ?_, fun z => ?_⟩
  · have e : discMove (-a) a = 0 := by
      simpa using discMove.inv ha (mem_closedBall_self zero_le_one)
    simp only [fill_eq ha, e]
    exact h
  · let n := discMove.circle (-a) hn
    let z' := n ∘ z
    have e : discMove.circle a ha (st W.U z') = st W.U z := by
      rw [tendsto_nhds_unique (tendsto_st ..) ((n.continuous.tendsto _).comp (tendsto_st W.U z))]
      apply Subtype.ext
      simpa [n] using discMove.inv hn (sphere_subset_closedBall (st W.U z).property)
    rw [← e]
    exact k z'

theorem full_pull {φ : ℂ → ℂ} (hf : AnalyticOnNhd ℂ φ 𝔻) (hm : Set.MapsTo φ 𝔻 𝕓) :
    Full (fun m => fill u (φ m.loc)) := by
  have km := hm.mono_right ball_subset_closedBall
  have tend (m : 𝕄) : Tendsto m.arg W.U (𝓝[𝔻] m.loc) :=
    tendsto_nhdsWithin_iff.mpr ⟨m.tendsto_loc, Eventually.of_forall m.mem⟩
  constructor
  · intro ε hε
    obtain ⟨B,b,t,ht,h,k⟩ := support_fill u (hm (mem_closedBall_self zero_le_one)) hε
    refine ⟨B,b,_, ht.comp (fun _ => hf) (fun _ => km), h, fun z => ?_⟩
    let m : 𝕄 := edge z
    exact gap_fill_le u _ ht k (φ ∘ m.arg) (fun i =>
      (mem_ball_zero_iff.mp (hm (m.mem i))).le) (hm m.mem_loc)
      ((hf.continuousOn _ m.mem_loc).tendsto.comp (tend m))
  · have h : Subharmonic (fun z => - vol (fill u z)) 𝔻 := by
      have hk := (harmonic_fill u).neg
      apply Subharmonic.harmonic
      · rw [← closure_ball _ one_ne_zero]
        exact hk.2
      · rw [interior_closedBall _ one_ne_zero]
        exact hk.1
    have k := h.comp_analytic hf km
    exact Subm.of_subharmonicLimit (fun _ => SubharmonicLimit.of_subharmonic k) (fun m =>
      (k.continuousOn _ m.mem_loc).tendsto.comp (tend m))

theorem diskSpace : DiskSpace (St A) := by
  refine DiskSpace.iff.mpr fun u => WHolo.of_interior (continuousOn_fill u) ?_
  rw [interior_closedBall _ one_ne_zero]
  exact fun φ hf hm v hv =>
    (full_center v).unique (full_pull u hf hm) (fun _ => hv _)

/-! ## Pad comparison for K.4 -/

theorem Seed.comparison_le {a : St A} {L ε : ℝ} (hL : 1 ≤ L)
    (t : Seed u a L ε) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    {ζ} (hζ : ζ ∈ 𝕓) (k : Tendsto w W.U (𝓝 ζ))
    (hu : Strip (fill u ζ) a L) :
    dist (Stable.pure (t.pad w)) (fill u ζ ⊠ Stable.pure t.b) ^ 2 ≤
      8 * L * (vol (fill u ζ ⊠ Stable.pure t.b) - vol (t.pad w)) +
      (16 * L * ε + ε ^ 2) := by
  have h := gap_fill_le u _ t.pad.ribbon t.bound w hw hζ k
  apply (sq_le ((Stable.strip_pure ..).mpr (t.bounded _ hw))
    ((strip_pack_right ..).mpr (hu.mono (by linarith)))).trans
  rw [gap, gap, sup_comm (fill u ζ ⊠ _), Stable.vol_pure]
  rw [gap] at h
  have hp : 0 ≤ L := by linarith
  linarith only [mul_le_mul_of_nonneg_left h hp, pow_le_pow_left₀ dist_nonneg t.close 2]

theorem hasPads [Seeds W] : HasPads W where
  obtain_pad {A g} hg {d L} hL hd {ε} hε := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ ε ∧ 16 * L * δ + δ^2 ≤ ε := by
      have hc : Continuous (fun δ => 16 * L * δ + δ^2) := by fun_prop
      exact Eventually.and self_mem_nhdsWithin (Eventually.and
        (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hε))
        ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (ge_mem_nhds (by simpa))))
    obtain ⟨δ,hδ,hd₁,hd₂⟩ := h.exists
    let u : C(Circle, St A) := ⟨fun z => g z,
      hg.continuousOn.comp_continuous continuous_subtype_val
        (fun z => sphere_subset_closedBall z.property)⟩
    have e := hg.eq_fill u (fun _ => rfl)
    obtain ⟨t⟩ := Seeds.seeds u d hL (fun z => hd _ (sphere_subset_closedBall z.property)) hδ
    refine ⟨_,t.b,t.pad,t.F,t.bounded, ?_, fun w hw ζ hz k => ?_⟩
    · rw [e (mem_closedBall_self zero_le_one), fill_zero, vol_pack, Stable.vol_pure,
          vol_wCenter, sub_le_iff_le_add]
      exact t.volume.trans (add_le_add le_rfl hd₁)
    · have hz' := mem_ball_zero_iff.mpr hz
      have hu := hd ζ (ball_subset_closedBall hz')
      rw [e (ball_subset_closedBall hz')] at hu ⊢
      exact (t.comparison_le u hL _ hw hz' k hu).trans (add_le_add le_rfl hd₂)

end

theorem nonempty_system [Seeds W] : Nonempty (System W) := by
  obtain ⟨_,_⟩ := ripe (W := W)
  exact ⟨{
    disk := fun _ => diskSpace
    order := fun _ => wOrder
    wet := wet
    gauge := gauge
    pads := hasPads
  }⟩

end

/-!
## Seeds by windows

Apply the finite sample support theorem to get the support result for
loops in a cell; descend along a retraction to unstabilized states.
-/

open Presentation Circuit LatticeAction Menu Window

section
variable {ι : Type} [Sound] [HasCellAction] [Supports] {W : Env ι}
variable {A : ThermalReg W.thermalScale}

theorem cell_loop (u : C(Circle, Cell W A)) (a : Cell W A)
    {L ε : ℝ} (hL : 1 ≤ L) (hu : ∀ z, Strip (u z) a L) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (S : Pad W (A ◇ B)),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Strip (S z) (a ⊠ b) (2 * L)) ∧
      (∫ z, vol (u z) ∂circleMeasure) + vol b ≤ vol (S 0) + ε ∧
      ∀ z, gap (S (edge z : Menu W.U).arg) (u (st W.U z) ⊠ b) ≤ ε := by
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
  refine ⟨B,cellO W B,S.gate swapG (boundedSurj_swap ..), fun z hz => ?_, ?_, fun z => ?_⟩
  · rw [← run_swap]
    exact (strip_run ..).mpr ((hs z hz).mono (by linarith))
  · change _ ≤ vol (run _ (S _)) + _
    rw [vol_cellO, vol_run]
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

variable [Stabilize.{1,1}]

theorem seeds : Seeds W where
  seeds {A} u a {L ε} hL hu hε := by
    -- Make base point and loop approximately pure, with a single spectator.
    obtain ⟨B,b,h⟩ := Stable.dense_retract
      ((isCompact_range u.continuous).insert a).totallyBounded (half_pos hε)
    let v : C(Circle, Cell W (A ◇ B)) :=
      ⟨fun z => Stable.retract (u z ⊠ Stable.pure b), by fun_prop⟩
    let p := Stable.retract (a ⊠ Stable.pure b)
    have hp : dist (a ⊠ Stable.pure b) (Stable.pure p) ≤ ε/2 :=
      (h a (Set.mem_insert ..)).le
    have hv (z) : dist (u z ⊠ Stable.pure b) (Stable.pure (v z)) ≤ ε/2 :=
      (h (u z) (Set.mem_insert_of_mem _ (Set.mem_range_self _))).le
    have hvol z : vol (v z) = vol (u z) + vol b := by
      simp [v]
    -- Apply the unstabilized result and transport the bounds.
    obtain ⟨C,c,S,hs,h₀,he⟩ := cell_loop v p hL
      (fun z => Stable.strip_retract ((strip_pack_right ..).mpr (hu z))) (half_pos hε)
    refine ⟨⟨_,b ⊠ c,S.gate assocG (boundedSurj_assoc ..),run assocG (p ⊠ c),
      ?_,fun z hz => (strip_run ..).mpr (hs z hz),fun z => ?_,?_⟩⟩
    · rw [Stable.pure_run, Stable.pure_pack, Stable.pure_pack, ← run_assoc,
          dist_run, dist_pack_right, dist_comm]
      exact hp.trans (by linarith)
    · change gap (Stable.pure (run _ (S _))) _ ≤ _
      rw [Stable.pure_run, Stable.pure_pack, ← run_assoc, gap_run]
      apply (gap_triangle _ (Stable.pure (v (st W.U z) ⊠ c)) _).trans
      rw [Stable.gap_pure, Stable.pure_pack, gap_pack_right]
      have k := (gap_le_dist ..).trans ((dist_comm ..).trans_le (hv (st W.U z)))
      exact (add_le_add (he z) k).trans_eq (add_halves ε)
    · change _ ≤ vol (run _ (S _)) + _
      rw [vol_pack, vol_run, script, meanPlate, plate_mid]
      simp_rw [hvol] at h₀
      have hcont : Continuous (fun z => vol (u z)) := continuous_vol.comp u.continuous
      rw [integral_add (CAT.loop_integrable hcont)
        (integrable_const _), integral_const, probReal_univ, one_smul] at h₀
      linarith only [h₀,hε]

end

/-- The actual construction does not need the heat-regime assumption
of the public instance interface. -/
theorem exists_system {ι : Type} [HasInterchange] [Supports] [Sound] [HasCellAction]
    [Stabilize.{1,1}] (W : Env ι) :
    Nonempty (System W) :=
  letI : Seeds W := seeds
  nonempty_system

theorem HasSystem.of_estimates : HasInterchange → Supports → HasSystem := by
  intro _ _
  constructor
  intro _ _ _ _ W _
  exact Disk.exists_system W

end OAI.NumberTheory.Transcendence.Schanuel.Disk
