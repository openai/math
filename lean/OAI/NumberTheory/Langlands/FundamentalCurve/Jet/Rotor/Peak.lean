module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TanRect
import OAI.NumberTheory.Langlands.Degree.Capacity
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore

/-!
# Detection on a full packet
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

namespace Rotor

variable [Ambient R] (h : Rotor l m)
include h
variable {C : R.Bundle} {Y Z : C.Cut} {a b f g : Profile G}
variable {p : Nat.Primes} {w x y c : ℝ}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "B" w:arg => C.tensor (t.T w)
local notation:max "P₀" => Port.tape (L := L)
local notation:max "J" w:arg f:arg => jet l m Port.tape w f C
local notation:max "D" w:arg f:arg => Port.D Port.tape l w f C
local notation:max "Γ" w:arg => KernelSource.sections (jetSource l) m w C


theorem sections_distance (hy : m.Code C Y) (full : f.mass = w) :
    dist (Γ w Y) (J w f Y) ≤ t.mult * (-C.rd Y) := by
  have fit : (P₀).Fits w f := full.le
  have hw : 0 ≤ w := fit.valid
  have le : Γ w Y ≤ J w f Y := by
    apply le_trans _ ((h.laws.lift fit).image_le hy.1 hw)
    rw [baseImage, Port.evG_tape, tMap_aid, Mor.aid_push]
    exact le_sup_left
  rw [dist_eq_rdist, rdist_of_le le,h.sec.rk_sections hw hy.1,
    h.laws.rank_jet fit hy.1, Port.S, h.setup.tape.rank hw, full]
  refine (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (C.degree.le_capacity w le_rfl
    hy.rational.coe_rd.le) h.setup.tape.mult_pos.le)).trans_eq ?_
  change _ - t.mult * _ = _
  ring

theorem almost_clear (hy : m.Core C Y) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in atTop, ∀ f : Profile G, f.mass = w →
      ∃ U, (B w).Clear U ∧ dist U (J w f Y) ≤ t.mult * w * ε := by
  obtain ⟨_,lim,k⟩ := h.laws.dense hy
  obtain ⟨n,close⟩ := (Metric.tendsto_nhds.mp lim _ (half_pos pos)).exists
  obtain ⟨X,hx,near⟩ : ∃ X, m.Code C X ∧ dist X Y ≤ ε/2 := ⟨_, (k n).1, close.le⟩
  filter_upwards [eventually_ge_atTop (-C.rd X / (ε/2))] with w hw f full
  have fit : (P₀).Fits w f := full.le
  have mul := h.setup.tape.mult_pos.le
  refine ⟨_,h.sec.clear_sections fit.valid hx.1,
    (dist_triangle _ (J w f X) _).trans ((add_le_add (h.sections_distance hx full)
      le_rfl).trans ?_)⟩
  rw [h.laws.dist_jet fit hx.1 hy, full]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ (half_pos pos)).mp hw) mul)
    (mul_le_mul_of_nonneg_left near (mul_nonneg mul fit.valid))).trans_eq (by ring)

variable [EvalRank] [TangentAPI]

omit h [Ambient R] in
theorem cost (hp : Specialization.Good s) (e : P.Eval p) (hc : C.Neutral)
    {U V} (hu : C.Clear U) (hv : C.Clear V) (Y Z : C.Cut) :
    gap Y Z ≤ e.tanGap s C Y Z + dist U Y + dist V Z := by
  have a := (gap_triangle Y U Z).trans (add_le_add le_rfl (gap_triangle U V Z))
  rw [← e.tanGap_clear s C hc hu hv] at a
  have b := (e.tanGap_triangle s C U Y V).trans (add_le_add
    (e.tanGap_bound ..) ((e.tanGap_triangle s C Y Z V).trans
      (add_le_add le_rfl (e.tanGap_bound ..))))
  rw [dist_eq_rdist, dist_eq_rdist, rdist,rdist]
  linarith

theorem peak (hy : m.Core C Y) (hz : m.Core C Z) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in atTop, ∀ f : Profile G, f.mass = w → ∀ p ∈ t.uses, ∀ e : P.Eval p,
      t.mult * w * (gap Y Z - ε) ≤ e.tanGap (P.spec p) (B w) (J w f Y) (J w f Z) := by
  filter_upwards [h.almost_clear hy (half_pos pos),h.almost_clear hz (half_pos pos)]
    with w y z f full p hp e
  have fit : (P₀).Fits w f := full.le
  obtain ⟨_,hu,u⟩ := y _ full
  obtain ⟨_,hv,vv⟩ := z _ full
  have neu := (h.laws.tape hy fit).neutral
  have bound := (cost (h.good hp) e neu hu hv (J w f Y) (J w f Z)).trans
    (add_le_add (add_le_add le_rfl u) vv)
  rw [h.laws.gap_jet fit hy hz,full] at bound
  linarith only [bound]

end Rotor
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
