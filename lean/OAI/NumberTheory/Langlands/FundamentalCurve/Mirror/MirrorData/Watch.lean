module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Lower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Payment

/-!
# Watchpoints: coordinating horizontal and vertical sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random
open Filter Topology
open scoped NNReal

variable {T L K V : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]


variable {ι : Type} [Fintype ι]

section Pin

variable {s : ι → ℝ≥0} {U : Filter (Draw T s)} {D : Degree L}
  {I : ℕ → Instrument T L K} (hu : Sampling s U) (hi : Probes I D)
  (F : ι → L)

omit [AddCommGroup T] [Ranked L] [CutOK L] [Fintype ι] in
private theorem pin (d : Draw T s) (R : T → L)
    (h : ∀ j, R (d.pos j) ≤ F j.1) :
    R ≤ d.pin F :=
  fun _ => le_iInf₂ fun j hj => hj ▸ h j

include hu hi

/-- Readout leakage, for any mask meeting the constraints. -/
theorem watch_reads {t : ℝ} {Y : L}
    (hy : (D + tilt s F).IsOpt t Y) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ d in U, ∀ k (R : T → L),
      ((I d.n).wt k : ℝ) ≤ tiles d.n * (load s - t - δ) →
      (∀ j, R (d.pos j) ≤ F j.1) → ∀ x, gap ((I d.n).read k R x) Y ≤ ε := by
  filter_upwards [hu.reads hi F hy hd he, on_draw hu hi.eventually_good] with d h g
  intro k R wt ok x
  refine (gap_mono_left (g.read_mono k (pin F d R ok) x) Y).trans ((h k x).1 ?_)
  unfold Random.target
  rw [← mul_sub]
  rwa [cast_tiles] at wt

/-- Mass estimate at exact weight. -/
theorem watch_mass (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in U, ∀ k (R : T → L),
      ((I d.n).wt k : ℝ) = tiles d.n * (load s - t) →
      (∀ j, R (d.pos j) ≤ F j.1) →
      (I d.n).mass k R ≤ tiles d.n * ((D + tilt s F).profit t + ε) := by
  filter_upwards [hu.mass hi F t he, on_draw hu hi.eventually_good] with d h g
  intro k R wt ok
  refine (g.mass_mono k (pin F d R ok)).trans ?_
  have up := (abs_le.mp (h k)).2
  rw [wt, cast_tiles, Random.target, sub_self, abs_zero, zero_mul, add_zero] at up
  rw [cast_tiles, mul_add, add_comm]
  exact sub_le_iff_le_add.mp up

end Pin

/-- Properties of vertical watchpoints at one scale. -/
structure Vigil (I : Instrument T L K) (H n : ℕ) (Y Z : L) (m c ε : ℝ)
    (W : Finset T) : Prop where
  count : (W.card : ℝ) ≤ tiles n * (2*(H : ℝ))
  mass (k) (R : T → L) :
    I.wt k = width H n → (∀ z ∈ W, R z ≤ Y) →
    I.mass k R ≤ tiles n * (c + ε)
  leakage (k) (R : T → L) :
    (I.wt k : ℝ) ≤ tiles n * (H + m) → (∀ z ∈ W, R z ≤ Y) →
    ∀ z, gap (I.read k R z) Z ≤ ε

/-- Vertical sampler. -/
theorem Realizes.vertical
    [Random.API] [AddCommGroup V] [Infinite T]
    {M : MirrorData L V} {I : V → ℕ → Instrument T L K}
    (h : M.Realizes I)
    {y : V} {H : ℕ} {Y Z : L} {m ε : ℝ}
    (hz : (M.checked y H Y).IsOpt (H - (m+1)) Z) (he : 0 < ε) :
    ∃ W : ℕ → Finset T, ∀ᶠ n in atTop,
      Vigil (I y n) H n Y Z m ((M.checked y H Y).profit H) ε (W n) := by
  classical
  let s : Unit → ℝ≥0 := fun _ => 2*H
  let F : Unit → L := fun _ => Y
  have rate : load s = 2*(H : ℝ) := by simp [load, s]
  have eq : M.checked y H Y = M.d y + tilt s F := by simp [checked, tilt, s, F]
  rw [eq] at hz ⊢
  obtain ⟨U,hu⟩ := API.sampling T h.torsion s
  have probes := h.probes y
  have draw := exists_draw hu ((watch_mass hu probes F H he).and
    (watch_reads hu probes F hz (show (0:ℝ)<1 from one_pos) he))
  refine Eventually.choice ?_
  filter_upwards [draw] with n hn
  obtain ⟨b,cost,read⟩ := hn
  refine ⟨Finset.univ.image b, ?_, ?_, ?_⟩
  · rw [← rate]
    apply le_trans _ (card_le s n)
    rw [← Finset.card_univ]
    exact_mod_cast Finset.card_image_le
  · intro k R wt ok
    refine cost k R ?_ (fun j => ok (b j) (by simp))
    rw [wt, cast_width, rate]
    ring
  · intro k R wt ok
    refine read k R ?_ (fun j => ok (b j) (by simp))
    rw [rate, show 2*(H : ℝ)-(H-(m+1))-1 = H+m by ring]
    exact wt

variable {s : ι → ℝ≥0}

/-- Horizontal reading at one scale and draw. -/
def Beam (I : Instrument T L K) (r : ι → ℤ) (F : ι → L) (d : Draw T s)
    (Y : L) (t δ ε : ℝ) (W : Finset T) : Prop :=
  ∀ w : ℤ, (w : ℝ) ≤ tiles d.n * (load s - t - δ) →
    ∀ z ∈ W, ∀ u, Shade I w (copies s d.n r) d.pos (copies s d.n F) z u →
      gap u Y ≤ ε

theorem horizontal
    {U : Filter (Draw T s)} {D : Degree L} {I : ℕ → Instrument T L K}
    (hu : Sampling s U) (hi : Probes I D)
    (r : ι → ℤ) (F : ι → L)
    {Y : L} {t δ ε : ℝ} (hy : (D + tilt s F).IsOpt t Y)
    (hd : 0 < δ) (he : 0 < ε)
    {W : ℕ → Finset T} {c : ℝ}
    (size : ∀ᶠ n in atTop, ((W n).card : ℝ) ≤ tiles n * c) :
    ∀ᶠ d in U, Beam (I d.n) r F d Y t δ ε (W d.n) := by
  classical
  let shift (n : ℕ) (z : T) (j : Charge s n) := r j.1 • z
  let S (n) := (W n).image (shift n)
  have small : ∃ h : ℕ, ∀ᶠ n in atTop, (S n).card ≤ n^h := by
    refine ⟨3, ?_⟩
    filter_upwards [size, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop c)] with n hn hc
    refine Finset.card_image_le.trans ?_
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, pow_succ, ← cast_tiles]
    exact hn.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  filter_upwards [hu.shifts S small (watch_reads hu hi F hy hd he)] with d H
  intro w wt z hz u read
  obtain ⟨k,R,x,rfl,sub,pin⟩ := read
  exact (gap_mono_left sub _).trans
    (H _ (Finset.mem_image_of_mem _ hz) k R wt pin x)

/-- Simultaneous horizontal and vertical watchpoints. -/
theorem Realizes.watch
    [AddCommGroup V] [Infinite T] [Random.API]
    {M : MirrorData L V} {I : V → ℕ → Instrument T L K}
    (h : M.Realizes I) {U : Filter (Draw T s)} (hu : Sampling s U)
    (r : ι → ℤ) (F : ι → L)
    {x y : V} {H : ℕ} {Y Z : L} {t m δ ε : ℝ}
    (hy : (M.tilted x s F).IsOpt t Y)
    (hz : (M.checked y H Y).IsOpt (H - (m+1)) Z)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ d in U, ∃ W : Finset T,
      Beam (I x d.n) r F d Y t δ ε W ∧
      Vigil (I y d.n) H d.n Y Z m ((M.checked y H Y).profit H) ε W := by
  obtain ⟨W,hw⟩ := h.vertical hz he
  have beam := horizontal hu (h.probes x) r F hy hd he (W := W) (hw.mono fun _ h => h.count)
  filter_upwards [beam,on_draw hu hw] with d b v
  exact ⟨_, b, v⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
