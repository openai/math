module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Layers
import OAI.NumberTheory.Langlands.Profile.Edge
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Uniform jet estimate on thin increments; exact gap law by refinement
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

omit h in
private theorem twice {T : Type*} [Lattice T] [Ranked T] [MetricSpace T] [RankMetric T]
    {x y : T} (he : rk x = rk y) : dist x y = 2 * gap x y := by
  rw [dist_eq_rdist, rdist, gap, gap, inf_comm, he]
  ring

theorem thin (hy : m.Core C Y) (ε) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
      ∀ {P₀ : Port L} {w} {a b : Profile G} {z}, a ≤ b → P₀.Fits w b →
      (b - a).Thin U c z →
      dist (layer l m P₀ w a b C Y) (grCyl l P₀ w a b C (m.act C z Y)) ≤
        t.mult * (b - a).mass * ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨Z,⟨hdeep,-⟩,hyz⟩ := Metric.mem_closure_iff.mp (Deep.dense h.opt hy) _ hδ
  obtain ⟨U,hU,c,hc,herr⟩ := Profile.eventually_thin.mp (h.error hdeep.1 hδ)
  refine ⟨U,hU,c,hc,fun {P₀ w a b z} hab hb ht => ?_⟩
  obtain ⟨u,hu,he⟩ := h.error_deep hab hb hdeep (m.act C z Z)
  have ht' : ((b - a).right z⁻¹).Thin U c 1 := by
    simpa using (Profile.thin_right z⁻¹).mpr ht
  have he' := herr _ ht' hu a z
  rw [Profile.right_inv_cancel', add_tsub_cancel_of_le hab, ← he, Profile.mass_right] at he'
  refine (dist_triangle4 _ (layer l m P₀ w a b C Z)
    (grCyl l P₀ w a b C (m.act C z Z)) _).trans ?_
  have hr : rk (layer l m P₀ w a b C Z) = rk (grCyl l P₀ w a b C (m.act C z Z)) := by
    rw [h.rank_layer hab hb hdeep.1, h.rk_cyl hab hb, h.act.rk_act hdeep.1]
  rw [h.dist_cyl hab hb, h.act.dist_act hdeep.1 hy z, dist_comm Z, twice hr]
  linarith only [h.dist_layer_le hab hb hy hdeep.1, he',
    mul_le_mul_of_nonneg_left hyz.le (mul_nonneg h.mult.le (b-a).mass_nonneg)]

theorem gap_add {d : Profile G} (hab : a ≤ b) (hbd : b ≤ d) (hd : port.Fits w d)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    gap (H w b d C Y) (H w b d C Z) + gap (H w a b C Y) (H w a b C Z) ≤
      gap (H w a d C Y) (H w a d C Z) := by
  rw [← h.grade hbd le_rfl hd hy, ← h.grade hbd le_rfl hd hz,
    ← h.grade hab hbd hd hy, ← h.grade hab hbd hd hz,
    ← h.grade (hab.trans hbd) le_rfl hd hy, ← h.grade (hab.trans hbd) le_rfl hd hz]
  exact gap_grCut_add (h.D_anti hd.valid hbd C) (h.D_anti hd.valid hab C) ..

omit h in
private theorem gap_triangle' {T : Type*} [Lattice T] [Ranked T] [MetricSpace T] [RankMetric T]
    (x a b y : T) : gap x y ≤ dist a x + gap a b + dist b y := by
  rw [dist_comm a, dist_eq_rdist, dist_eq_rdist]
  exact (gap_triangle x b y).trans (add_le_add ((gap_triangle x a b).trans
    (add_le_add (gap_le_rdist ..) le_rfl)) (gap_le_rdist ..))

variable [T2Space G]

theorem gap_layer (hab : a ≤ b) (hb : port.Fits w b)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    gap (H w a b C Y) (H w a b C Z) = r * gap Y Z := by
  have hsplit : Profile.Splits (port.Fits (G := G) w) := by
    simpa only [true_and] using Profile.splits_all.restrict (port.Fits (G := G) w)
      (fun _ _ _ _ hle _ hb => hb.mono hle)
  refine le_antisymm (h.gap_layer_le hab hb hy hz) ?_
  have ht : Tendsto (fun ε : ℝ => r * (gap Y Z - 2 * ε)) (𝓝[>] 0)
      (𝓝 (r * gap Y Z)) := by
    have hv : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hv.const_mul 2 |>.const_sub (gap Y Z) |>.const_mul r)
  refine le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => ?_)
  refine hsplit.induction_edge (fun a b => t.mult * (b-a).mass * (gap Y Z - 2*ε) ≤
    gap (H w a b C Y) (H w a b C Z)) ?_ ?_ (hb.mono hab) hb hab
  · intro i j k _ _ hk hij hjk ih ij
    refine le_trans (le_trans ?_ (add_le_add ij ih)) (h.gap_add hij hjk hk hy hz)
    rw [Profile.mass_sub_of_le hij, Profile.mass_sub_of_le hjk,
      Profile.mass_sub_of_le (hij.trans hjk)]
    exact le_of_eq (by ring)
  · intro z
    obtain ⟨_,hU,_,hc,h₁⟩ := h.thin hy ε hε
    obtain ⟨_,hV,_,hd,h₂⟩ := h.thin hz ε hε
    filter_upwards [Profile.edge_valid _ z, Profile.edge_thin _ z hU hc,
      Profile.edge_thin _ z hV hd] with i ⟨_,hi,hle⟩ hi₁ hi₂
    have hh := (gap_triangle' ..).trans (add_le_add (add_le_add (h₁ hle hi hi₁) le_rfl)
      (h₂ hle hi hi₂))
    rw [h.gap_cyl hle hi, h.act.gap_act hy hz z] at hh
    linarith only [hh]

theorem dist_layer (hab : a ≤ b) (hb : port.Fits w b)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    dist (H w a b C Y) (H w a b C Z) = r * dist Y Z := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, h.gap_layer hab hb hy hz,
    h.gap_layer hab hb hz hy, mul_add]

theorem sup (hab : a ≤ b) (hb : port.Fits w b)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    H w a b C (Y ⊔ Z) = H w a b C Y ⊔ H w a b C Z := by
  have hc := h.act.core_sup hy hz
  refine (eq_of_le_of_rk_ge (sup_le (h.mono_layer hb hy hc le_sup_left)
    (h.mono_layer hb hz hc le_sup_right)) ?_).symm
  have ht := h.gap_layer hab hb hy hz
  rw [gap_eq, gap_eq, h.rank_layer hab hb hz] at ht
  rw [h.rank_layer hab hb hc]
  linarith only [ht]

theorem inf (hab : a ≤ b) (hb : port.Fits w b)
    (hy : m.Core C Y) (hz : m.Core C Z) :
    H w a b C (Y ⊓ Z) = H w a b C Y ⊓ H w a b C Z := by
  have hc := h.act.core_inf hy hz
  refine eq_of_le_of_rk_ge (le_inf (h.mono_layer hb hc hy inf_le_left)
    (h.mono_layer hb hc hz inf_le_right)) ?_
  have ht := h.gap_layer hab hb hy hz
  rw [gap, gap, h.rank_layer hab hb hy] at ht
  rw [h.rank_layer hab hb hc]
  linarith only [ht]

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
