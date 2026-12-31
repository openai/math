module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Deck.Deal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Clock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Mode
public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier

/-!
# Setup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}

/-- Fixed setup for all frames. -/
structure System (t : VTape R G) where
  mode : TimeMode G
  a : ℝ
  ge : 1 ≤ a
  pure : LProfile G → Prop
  wave : ExactWaves mode pure
  V : MatrixVolume.Volume mode.dim
  laws : MatrixVolume.Laws mode.alg a V
  realizes : t.Realizes mode pure a V
  mixed : MatrixVolume.Mixed mode.alg a V
  d : Tick → Deck t
  deal (i) : (d i).Deal i.δ

namespace System
variable (T : System t)

abbrev M := ModeAlg.ofTimeMode T.mode T.ge

def coord (p : LProfile G) : T.M.Mat := ⟨p.coord T.mode, p.coord_mem T.mode⟩

@[simp] lemma coord_val (p) : (T.coord p).val = p.coord T.mode := rfl

@[simp] lemma coord_zero : T.coord 0 = 0 := by ext : 1; simp

lemma coord_rev (p) : T.coord p.rev = star (T.coord p) := by ext : 1; simp

end System

/-- Row length. -/
def spread (b : Bool) (i : Tick) : ℕ := if b then i.n else 1

lemma spread_pos (b) (i) : 0 < spread b i := by cases b; exact Nat.zero_lt_succ _; exact i.npos

def dilution (b) (i) := Real.sqrt (spread b i) * Real.sqrt i.n

lemma dilution_pos (b i) : 0 < dilution b i := by
  have := i.npos
  have := spread_pos b i
  unfold dilution
  positivity

/-- A stay cable, from a pin to one row of anchors. Pure. Cheap at anchor end.
Dilution-scaled coordinate has finite limit. -/
structure Ray (T : System t) (b : Bool) : Type where
  wave : Tick → LProfile G
  pure (i) : T.pure (wave i)
  cheap (i) : spread b i * (wave i).mass ≤ i.δ
  tip : T.M.Mat
  limit : Tendsto (fun i ↦ dilution b i • T.coord (wave i)) later (𝓝 tip)

namespace Ray

variable {T : System t} {b : Bool} (r : Ray T b)

def q (i : Tick) := dilution b i • T.coord (r.wave i)

lemma coord (i) : T.coord (r.wave i) = (dilution b i)⁻¹ • r.q i :=
  (inv_smul_smul₀ (dilution_pos ..).ne' _).symm

lemma tendsto : Tendsto r.q later (𝓝 r.tip) := r.limit

def Static : Prop := ∀ i, r.q i = r.tip

def cost (i : Tick) := (i.n : ℝ) * (r.wave i).moment

lemma cost_nn (i) : 0 ≤ r.cost i := mul_nonneg (by positivity) (LProfile.moment_nonneg _)

instance : Zero (Ray T b) where
  zero := {
    wave := fun _ ↦ 0
    pure := fun _ ↦ T.wave.zero
    cheap := by intro i; simpa using i.pos.le
    tip := 0
    limit := by simp
  }

@[simp] lemma wave_zero : (0 : Ray T b).wave = fun _ ↦ 0 := rfl
@[simp] lemma tip_zero : (0 : Ray T b).tip = 0 := rfl
@[simp] lemma q_zero (i) : (0 : Ray T b).q i = 0 := by simp [q]
@[simp] lemma cost_zero (i) : (0 : Ray T b).cost i = 0 := by simp [cost]

end Ray
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
