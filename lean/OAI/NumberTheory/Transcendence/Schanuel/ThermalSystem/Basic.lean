module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation

/-!
# Thermal systems on dyadic registers

A thermal system supports interpolation on the disk, circuit actions,
products and GHZ states. The rate is the limit of ε² times the natural
logarithm of the dimension. The distance estimates use registers of
dyadic dimension and finite rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Filter Topology

variable {ι : Type}

namespace Presentation

/-- A dyadic dimension at every index. -/
def Reg.Dyadic (X : Reg ι) : Prop :=
  ∀ i, ∃ n : ℕ, Fintype.card (X i) = 2 ^ n

namespace ThermalReg

variable {w : ThermalScale ι}

/-- Rate means the asymptotic log dimension in units of `eps`. -/
def HasRate (X : ThermalReg w) (c : ℝ) : Prop :=
  Tendsto (fun i => w.eps i ^ 2 * Real.log (X.dim i)) w.U (𝓝 c)

def rate (X : ThermalReg w) : ℝ :=
  limUnder w.U fun i => w.eps i ^ 2 * Real.log (X.dim i)

/-- A dyadic-dimension register with finite rate. -/
structure Warm (X : ThermalReg w) : Prop where
  dyadic : X.Dyadic
  hasRate : X.HasRate X.rate

variable {X Y : ThermalReg w} {c d : ℝ}

lemma HasRate.rate (h : X.HasRate c) : X.rate = c :=
  Tendsto.limUnder_eq h

lemma HasRate.warm (h : X.HasRate c) (h' : X.Dyadic) : X.Warm :=
  ⟨h', h.rate.symm ▸ h⟩

lemma HasRate.nonneg (h : X.HasRate c) : 0 ≤ c := by
  apply ge_of_tendsto' h
  intro i
  have : 1 ≤ X.dim i := by
    unfold Frame.dim
    exact_mod_cast Fintype.card_pos
  exact mul_nonneg (sq_nonneg _) (Real.log_nonneg this)

lemma Warm.nonneg (h : X.Warm) : 0 ≤ X.rate := h.hasRate.nonneg

lemma HasRate.pair (h : X.HasRate c) (h' : Y.HasRate d) :
    (X ◇ Y).HasRate (c + d) := by
  apply (Tendsto.add h h').congr'
  refine Eventually.of_forall fun i => ?_
  change _ = _ * Real.log ((X.toFrame.prod Y.toFrame).dim i)
  rw [Frame.dim_prod, Real.log_mul (X.dim_pos i).ne' (Y.dim_pos i).ne', mul_add]

lemma Warm.pair (h : X.Warm) (h' : Y.Warm) : (X ◇ Y).Warm := by
  apply (h.hasRate.pair h'.hasRate).warm
  intro i
  obtain ⟨n, hn⟩ := h.dyadic i
  obtain ⟨m, hm⟩ := h'.dyadic i
  refine ⟨n + m, ?_⟩
  rw [pow_add, ← hn, ← hm]
  exact Fintype.card_prod _ _

lemma HasRate.equiv (h : X.HasRate c) (e : ∀ i, X i ≃ Y i) :
    Y.HasRate c := by
  apply Tendsto.congr' _ h
  refine Eventually.of_forall fun i => ?_
  simp only [Frame.dim, Fintype.card_congr (e i)]

lemma Warm.equiv (h : X.Warm) (e : ∀ i, X i ≃ Y i) : Y.Warm := by
  apply (h.hasRate.equiv e).warm
  intro i
  rw [← Fintype.card_congr (e i)]
  exact h.dyadic i

lemma hasRate_unit : (unitR : ThermalReg w).HasRate 0 := by
  have e (i : ι) : (unitR : ThermalReg w).dim i = 1 := by
    change (Fintype.card Unit : ℝ) = 1
    simp
  simpa only [HasRate, e, Real.log_one, mul_zero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (w.U : Filter ι)))

lemma warm_unit : (unitR : ThermalReg w).Warm :=
  hasRate_unit.warm fun _ => ⟨0, by rw [pow_zero]; exact Fintype.card_unique (α := Unit)⟩

end ThermalReg
end Presentation

open Presentation

/-- A stabilized engine. GHZ claims apply on the half-plane
`b ≤ t`, to warm registers only. -/
structure ThermalSystem (w : ThermalScale ι) where
  state (X : ThermalReg w) : Type 1
  [metricSpace (X) : MetricSpace (state X)]
  [completeSpace (X) : CompleteSpace (state X)]
  [catSpace (X) : CAT.Space (state X)]
  [wSpace (X) : CAT.WSpace (state X)]
  [diskSpace (X) : CAT.DiskSpace (state X)]
  [wires : Wires state]
  [rig : IsometricGates state]
  [nice : Nice state]
  [wet : PreservesInterpolation state]
  [sat : Saturated state]

  /-- Equality on a large set gives equality of actions. -/
  run_congr {X Y : ThermalReg w} {g h : X ⇝ Y}
    (e : ∀ᶠ i in (w.U : Filter ι), g.mat i = h.mat i)
    (x : state X) : run g x = run h x
  /-- A relabeling moving a negligible fraction of labels is free. -/
  perm_small {X : ThermalReg w} (e : ∀ i, X i ≃ X i)
    (h : Tendsto (fun i => (Fintype.card {x // e i x ≠ x} : ℝ) / X.dim i) w.U (𝓝 0))
    (x : state X) : run (MatrixIso.perm e) x = x

  /-- GHZ state on a temperature interval; equal endpoints give a wire. -/
  ghz (X : ThermalReg w) (b t : ℝ) : state X

  /-- Origin on all registers. -/
  cold (X : ThermalReg w) : state X
  pack_cold (X Y : ThermalReg w) : cold X ⊠ cold Y = cold (X ◇ Y)
  run_cold {X Y : ThermalReg w} (e : ∀ i, X i ≃ Y i) : run (MatrixIso.perm e) (cold X) = cold Y
  cold_unit : cold unitR = vac

  ghz_zero (X : ThermalReg w) : ghz X 0 0 = cold X
  ghz_unit {b t : ℝ} (h : b ≤ t) : ghz unitR b t = vac

  pack_ghz {X Y : ThermalReg w} (hX : X.Warm) (hY : Y.Warm)
    {b t : ℝ} (h : b ≤ t) :
    ghz X b t ⊠ ghz Y b t = ghz (X ◇ Y) b t

  dist_ghz_sq {X : ThermalReg w} (hX : X.Warm)
    {b t b' t' : ℝ} (h : b ≤ t) (h' : b' ≤ t') :
    dist (ghz X b t) (ghz X b' t') ^ 2 =
      X.rate / 2 * ((b - b') ^ 2 + (t - t') ^ 2)

  run_ghz {X Y : ThermalReg w} (e : ∀ i, X i ≃ Y i) (hX : X.Warm)
    {b t : ℝ} (h : b ≤ t) :
    run (MatrixIso.perm e) (ghz X b t) = ghz Y b t

  /-- The longer interval controls a permutation on the shorter. -/
  ghz_ctrl {X Y : ThermalReg w} (e : ∀ i, (X i × Y i) ≃ (X i × Y i))
    (he : ∀ i p, (e i p).1 = p.1)
    (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (MatrixIso.perm e) (ghz X a d ⊠ ghz Y b c) = ghz X a d ⊠ ghz Y b c

  /-- A wire allows unitary changes of basis. -/
  ghz_unitary {X : ThermalReg w} (g : X ⇝ X)
    (he : ∀ i, (g.mat i).conjTranspose * g.mat i = 1)
    (hX : X.Warm) (b : ℝ) :
    run g (ghz X b b) = ghz X b b

namespace ThermalSystem

attribute [instance] metricSpace completeSpace catSpace wSpace diskSpace wires rig nice wet sat

variable {w : ThermalScale ι}

instance : CoeFun (ThermalSystem w) (fun _ => ThermalReg w → Type 1) := ⟨state⟩

instance (E : ThermalSystem w) (X : ThermalReg w) : Nonempty (E X) := ⟨E.ghz X 0 0⟩

end ThermalSystem
