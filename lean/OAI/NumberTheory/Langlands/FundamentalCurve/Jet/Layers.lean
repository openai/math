module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Bench.TapeJet
public import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Mor.QuotIsoRank

/-!
# Basic rank and cylinder laws on jet grades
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

abbrev grCyl (l : t.Label G) (port : Port L) (w : ℝ) (a b : Profile G)
    (C : R.Bundle) (Y : C.Cut) : (C.tensor (port.S t w)).Cut :=
  Y.grCol (port.F l w b) (port.F l w a)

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
local notation "r" => t.mult * Profile.mass (b - a)
local notation "H" => layer l m port
local notation "K" => grCyl l port

theorem D_layer (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y) :
    D w b C ≤ H w a b C Y :=
  le_inf (h.D_jet hb hy) (h.D_anti hb.valid hab _)

theorem grade (hab : a ≤ b) (hbf : b ≤ f) (hf : port.Fits w f) (hy : m.Core C Y) :
    grCut (D w b C) (D w a C) (J w f C Y) = H w a b C Y := by
  rw [grCut_alt (h.D_anti hf.valid hab _), h.restrict hf hy hbf, layer]

theorem rank_layer (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y) :
    rk (H w a b C Y) = rk (D w b C) + r * rk Y := by
  have e := rk_sup_add_rk_inf (J w b C Y) (D w a C)
  rw [h.restrict hb hy hab, h.rank hb hy, h.rank (hb.mono hab) hy] at e
  rw [layer, Profile.mass_sub_of_le hab]
  linarith only [e]

theorem mono_layer (hb : port.Fits w b) (hy : m.Core C Y) (hz : m.Core C Z) (hle : Y ≤ Z) :
    H w a b C Y ≤ H w a b C Z := inf_le_inf (h.mono hb hy hz hle) le_rfl

theorem gap_layer_le (hab : a ≤ b) (hb : port.Fits w b)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    gap (H w a b C Y) (H w a b C Z) ≤ r * gap Y Z := by
  have hyz := h.act.core_sup hy hz
  rw [gap_eq, gap_eq]
  refine (sub_le_sub_right (rk_mono (sup_le (h.mono_layer hb hy hyz le_sup_left)
    (h.mono_layer hb hz hyz le_sup_right))) _).trans ?_
  rw [h.rank_layer hab hb hz, h.rank_layer hab hb hyz]
  exact le_of_eq (by ring)

theorem dist_layer_le (hab : a ≤ b) (hb : port.Fits w b)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    dist (H w a b C Y) (H w a b C Z) ≤ r * dist Y Z := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, mul_add]
  exact add_le_add (h.gap_layer_le hab hb hy hz) (h.gap_layer_le hab hb hz hy)

theorem mass_eq (hab : a ≤ b) (hb : port.Fits w b) :
    rk (port.F l w a) - rk (port.F l w b) = r := by
  rw [h.pkt.rank hb, h.pkt.rank (hb.mono hab), Profile.mass_sub_of_le hab]; ring

theorem rk_cyl (hab : a ≤ b) (hb : port.Fits w b) (C Y) :
    rk (K w a b C Y) = rk (D w b C) + r * rk Y := by
  rw [← h.mass_eq hab hb]
  exact Sb.rk_grCol _ (h.pkt.anti hb.valid hab)

theorem gap_cyl (hab : a ≤ b) (hb : port.Fits w b) (C Y Z) :
    gap (K w a b C Y) (K w a b C Z) = r * gap Y Z := by
  rw [← h.mass_eq hab hb]
  exact Sb.gap_grCol _ _ (h.pkt.anti hb.valid hab)

theorem dist_cyl (hab : a ≤ b) (hb : port.Fits w b) (C Y Z) :
    dist (K w a b C Y) (K w a b C Z) = r * dist Y Z := by
  rw [← h.mass_eq hab hb]
  exact Sb.dist_grCol _ _ (h.pkt.anti hb.valid hab)

theorem rad_layer (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y)
    (hp : p ∈ t.uses) (hw : w ≤ u) :
    (C.gen ◁ₐ port.radG t p w u).pull (H u a b C Y) = H w a b C Y := by
  rw [layer, layer, Mor.pull_inf, h.rad hb hy hp hw, (h.pkt.radD (hb.mono hab) hp hw C).pull]

theorem res_layer (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y)
    (hle : port' ≤ port) (hb' : port'.Fits w b) :
    (C.gen ◁ₐ port.resG port' t w).pull (layer l m port' w a b C Y) = H w a b C Y := by
  rw [layer, layer, Mor.pull_inf, h.res hb hy hle hb',
    (h.pkt.resD (hb.mono hab) hle (hb'.mono hab) C).pull]

theorem error_rad (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y)
    (hp : p ∈ t.uses) (hw : w ≤ u) (Z : C.Cut) :
    gap (H w a b C Y) (K w a b C Z) = gap (H u a b C Y) (K u a b C Z) := by
  rw [← (h.pkt.radD hb hp hw C).gap_pull (Mor.gap_gc _) (h.D_layer hab (hb.up hw) hy)
      (show D u b C ≤ K u a b C Z from le_grCut),
    h.rad_layer hab hb hy hp hw, grCyl, grCyl, Sb.grCol_pull _ _
      (h.pkt.anti (hb.up hw).valid hab),
    (h.pkt.rad hb hp hw).pull, (h.pkt.rad (hb.mono hab) hp hw).pull]

theorem error_res (hab : a ≤ b) (hb : port.Fits w b) (hy : m.Core C Y)
    (hle : port' ≤ port) (hb' : port'.Fits w b) (Z : C.Cut) :
    gap (H w a b C Y) (K w a b C Z) =
      gap (layer l m port' w a b C Y) (grCyl l port' w a b C Z) := by
  rw [← (h.pkt.resD hb hle hb' C).gap_pull (Mor.gap_gc _) (h.D_layer hab hb' hy)
      (show port'.D l w b C ≤ grCyl l port' w a b C Z from le_grCut),
    h.res_layer hab hb hy hle hb', grCyl, grCyl, Sb.grCol_pull _ _ (h.pkt.anti hb'.valid hab),
    (h.pkt.res hb hle hb').pull, (h.pkt.res (hb.mono hab) hle (hb'.mono hab)).pull]

omit h in
private theorem grGap {T : Type*} [Lattice T] [Ranked T] {i j : T} (hle : i ≤ j) (x y : T) :
    gap ((x ⊔ i) ⊓ j) (grCut i j y) = gap (x ⊓ j) (y ⊔ i) := by
  have e : (x ⊔ i) ⊓ j ≤ j := inf_le_right
  calc
    _ = gap ((x ⊔ i) ⊓ j) (y ⊔ i) := by
      rw [grCut_alt hle, gap, gap, inf_comm (y ⊔ i), ← inf_assoc, inf_eq_left.mpr e]
    _ = _ := by
      rw [← grCut_alt hle, grCut, gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem error_deep (hab : a ≤ b) (hb : port.Fits w b) (hy : Deep m C Y) (Z : C.Cut) :
    ∃ u ≥ 0,
      gap (H w a b C Y) (K w a b C Z) =
       gap ((jetSource l).prior m u C Y a) (Z.boxPlus (l.kernel u b)) := by
  obtain ⟨hy,k,hk⟩ := hy
  obtain ⟨p,hp⟩ := h.usa
  obtain ⟨u,hwu,hmu,hu⟩ := ((eventually_ge_atTop w).and ((eventually_ge_atTop b.mass).and
    (eventually_ge_atTop (b.mass-k)))).exists
  have hb' : (@Port.tape L).Fits u b := hmu
  refine ⟨u,hb'.valid,?_⟩

  rw [h.error_rad hab hb hy hp hwu, ← h.error_res hab hb' hy port.le_tape (hb.up hwu), layer,
    ← h.image_eq hb' hy hk hb'.valid (sub_le_iff_le_add.mp hu), base_tape]
  exact grGap (h.D_anti hb'.valid hab C) (Γ u C Y) ((tRight (t.T u).gen).sub Z)

theorem clear (hab : a ≤ b) (hb : port.Fits w b) (hc : C.Neutral) (hy : C.Clear Y) :
    H w a b C Y = K w a b C Y := by
  have hcy := h.act.core_clear hc hy
  obtain ⟨u,hu,e⟩ := h.error_deep hab hb ⟨hcy,0,SlopeLower.clear hc hy⟩ Y
  refine eq_of_le_of_rk_ge (gap_eq_zero.mp ?_) ?_
  · rw [e, gap_eq_zero, KernelSource.prior, h.sec.sections_clear hu hc hy]
    exact inf_le_left.trans le_sup_left
  · rw [h.rank_layer hab hb hcy, h.rk_cyl hab hb]

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
