module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.BoundedCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Mor.QuotIsoRank
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Finite-width jet approximants: rank and pair bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

theorem le_base (l : t.Label G) (m : Sample P G) (port : Port L) (w f C Y) :
    port.D l w f C ≤ baseImage l m port w f C Y :=
  le_sup_right

/-- Bundle the inputs needed for generic jet proofs. -/
structure Bench [Ambient R] (l : t.Label G) (m : Sample P G) : Prop extends Setup l m where
  pkt : PacketLaws l
  opt : m.OptimizerLaws
  sec : (jetSource l).SectionLaws m
  pair : (jetSource l).PairLaws (jetSource l) m
  error {C Y} (hy : m.Core C Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin G, ∀ {w}, 0 ≤ w →
      ∀ M z, gap ((jetSource l).prior m w C Y M)
        ((m.act C z Y).boxPlus (l.kernel w (M + f.right z))) ≤ t.mult * f.mass * ε

namespace Bench

variable [Ambient R] (h : Bench l m)
include h
variable {A C : R.Bundle} {X : A.Cut} {Y Z : C.Cut}
variable {p q : Nat.Primes} {u v w k : ℝ} {a b f : Profile G}
variable {port' : Port L}

local notation "D" => port.D l
local notation "J" => jet l m port
local notation "B" => baseImage l m port
local notation "V" => approx l m port
local notation "Γ" => KernelSource.sections (jetSource l) m
local notation "r" => t.mult * f.mass

theorem act : m.Action := h.opt.toAction

theorem mult : 0 < t.mult := h.good.source.mult_pos

theorem base_formula (hw : 0 ≤ w) (hf : port.Fits w f) (hy : m.Core C Y) :
    rk (B w f C Y) - rk (D w f C) =
      t.mult * (C.degree.capacity Y w - C.degree.capacity Y (w - f.mass)) := by
  rw [baseImage, ← gap_eq, Mor.gap_gc, Port.evD h.tape h.label hw hf, gap]
  change rk (Γ w C Y) - rk ((jetSource l).prior m w C Y f) = _
  rw [h.sec.rk_sections hw hy, h.sec.rk_prior hw hy, ← mul_sub]

theorem base_le (hw : 0 ≤ w) (hf : port.Fits w f) (hy : m.Core C Y) :
    rk (B w f C Y) - rk (D w f C) ≤ r * rk Y := by
  rw [h.base_formula hw hf hy, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.mult.le
  simpa using C.degree.capacity_sub_le Y (sub_le_self w f.mass_nonneg)

theorem base_rk (hw : 0 ≤ w) (hf : port.Fits w f) (hy : m.Core C Y)
    (hk : SlopeLower C Y k) (hk' : f.mass ≤ w + k) :
    rk (B w f C Y) - rk (D w f C) = r * rk Y := by
  rw [h.base_formula hw hf hy, hk.capacity (f.mass_nonneg.trans hk'),
    hk.capacity (by linarith only [hk'])]
  ring

theorem rad_sections (hu : 0 ≤ u) (hy : m.Core C Y) (hp : p ∈ t.uses) (huv : u ≤ v) :
    (C.gen ◁ₐ t.radTG p u v).push (Γ u C Y) ≤ Γ v C Y :=
  h.pair.push_sections hu (hu.trans huv) (Eventually.of_forall fun _ _ =>
    Mor.push_le_iff.mpr (h.label.kernel_rad_pull h.tape hp hu huv _).ge) hy

theorem rad_base (hu : 0 ≤ u) (hf : port.Fits u f)
    (hy : m.Core C Y) (hz : m.Core C Z) (hyz : Y ≤ Z)
    (hp : p ∈ t.uses) (huv : u ≤ v) :
    B u f C Y ≤ (C.gen ◁ₐ port.radG t p u v).pull (B v f C Z) := by
  rw [← Mor.push_le_iff, baseImage, baseImage, Mor.push_sup]
  refine sup_le_sup ?_ (h.pkt.radD hf hp huv C).push_le
  rw [← Mor.seq_push, ← wl_seq, ← Port.radG_ev h.tape hu hp huv, wl_seq, Mor.seq_push]
  exact Mor.push_mono _ ((h.rad_sections hu hy hp huv).trans
    (h.sec.sections_mono (hu.trans huv) hy hz hyz))

theorem D_approx (hf : port.Fits w f) (hp : p ∈ t.uses) (hu : w ≤ u) (C Y) :
    D w f C ≤ V w f C Y p u :=
  (h.pkt.radD hf hp hu C).pull_le (le_base ..)

theorem approx_rank (hf : port.Fits w f) (hy : m.Core C Y)
    (hp : p ∈ t.uses) (hw : w ≤ u) (hu : 0 ≤ u)
    (hk : SlopeLower C Y k) (hk' : f.mass ≤ u + k) :
    rk (V w f C Y p u) = rk (D w f C) + r * rk Y := by
  rw [approx, ← sub_eq_iff_eq_add', (h.pkt.radD hf hp hw C).rk_sub (Mor.gap_gc _) (le_base ..)]
  exact h.base_rk hu (hf.up hw) hy hk hk'

theorem pair_approx (hf : port.Fits w f) (hy : m.Core C Y) (hz : m.Core C Z)
    (hp : p ∈ t.uses) (hwu : w ≤ u) (hu : 0 ≤ u) (hq : q ∈ t.uses) (hwv : w ≤ v) (hv : 0 ≤ v) :
    rk (V w f C Y p u ⊔ V w f C Z q v) ≤ rk (D w f C) + r * rk (Y ⊔ Z) := by
  -- Both fit in the image at a common width via a commuting square.
  let j := u - w + v
  have huj : u ≤ j := by dsimp [j]; linarith only [hwv]
  have hvj : v ≤ j := le_add_of_nonneg_left (sub_nonneg.mpr hwu)
  have s := (h.pkt.radD hf hp hwu C).seq (h.pkt.radD (hf.up hwu) hq huj C)
  have hyz := h.act.core_sup hy hz
  rw [← sub_le_iff_le_add']
  refine le_trans ?_ (h.base_le (hu.trans huj) (hf.up (hwu.trans huj)) hyz)
  rw [← s.rk_sub (Mor.gap_gc _) (le_base ..)]
  refine sub_le_sub_right (rk_mono (sup_le ?_ ?_)) _
  · rw [approx, Mor.seq_pull]
    exact Mor.pull_mono _ (h.rad_base hu (hf.up hwu) hy hyz le_sup_left hq huj)
  · rw [← wl_seq, Port.radG_comm h.tape hf.valid hp hq hwu hwv (show u-w=j-v by dsimp [j]; ring),
      wl_seq, approx, Mor.seq_pull]
    exact Mor.pull_mono _ (h.rad_base hv (hf.up hwv) hz hyz le_sup_right hp hvj)

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
