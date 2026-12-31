module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.BaseImage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Diag.Graph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Existence and uniqueness of generic jets on the core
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
local notation "r" => t.mult * f.mass

theorem usa : t.uses.Nonempty := h.tape.uses_nonempty

def diag (hf : port.Fits w f) (C : R.Bundle) :
    Diag C.Cut (C.tensor (port.S t w)).Cut where
  «V» Y X := m.Core C Y ∧ ∃ p ∈ t.uses, ∃ u ≥ w, 0 ≤ u ∧ X = V w f C Y p u
  «r» := r
  c := rk (D w f C)
  pair := by
    rintro _ _ ⟨hy, p, hp, u, hwu, hu, rfl⟩ _ _ ⟨hz, q, hq, v, hwv, hv, rfl⟩
    exact h.pair_approx hf hy hz hp hwu hu hq hwv hv

theorem isJet_iff (hf : port.Fits w f) {T} :
    IsJet l m port w f C Y T ↔ (h.diag hf C).Extends Y T := by
  refine ⟨fun hj => ⟨hj.rank,?_⟩, fun e => ⟨e.1,fun _ hz _ hp _ hw hu =>
    e.2 ⟨hz, _, hp, _, hw, hu, rfl⟩⟩⟩
  rintro _ _ ⟨hz, _, hp, _, hw, hu, rfl⟩
  exact hj.bound _ hz _ hp _ hw hu

theorem full (hf : port.Fits w f) (hp : p ∈ t.uses) (hy : Deep m C Y) :
    ∀ᶠ u in atTop, (h.diag hf C).full Y (V w f C Y p u) := by
  obtain ⟨hy,k,hk⟩ := hy
  filter_upwards [eventually_ge_atTop w, eventually_ge_atTop 0,
    eventually_ge_atTop (f.mass-k)] with u hw hu hk'
  exact ⟨⟨hy,p,hp,u,hw,hu,rfl⟩, h.approx_rank hf hy hp hw hu hk (sub_le_iff_le_add.mp hk')⟩

theorem lim (hf : port.Fits w f) (hy : m.Core C Y) :
    (h.diag hf C).Lim Y (J w f C Y) := by
  obtain ⟨p,hp⟩ := h.usa
  have : ∃ T, (h.diag hf C).Lim Y T := by
    refine Diag.exists_lim (closure_mono ?_ (Deep.dense h.opt hy))
    intro Z hz
    obtain ⟨_, hZ⟩ := (h.full hf hp hz.1).exists
    exact ⟨_, hZ⟩
  obtain ⟨T,hT⟩ := this
  have e : ∃ T, IsJet l m port w f C Y T := ⟨T, (h.isJet_iff hf).mpr hT.extends'⟩
  rw [jet, dite_eq_left e, ← hT.unique' ((h.isJet_iff hf).mp e.choose_spec)]
  exact hT

theorem criterion (hf : port.Fits w f) (hy : m.Core C Y) :
    IsJet l m port w f C Y (J w f C Y) :=
  (h.isJet_iff hf).mpr (h.lim hf hy).extends'

theorem unique (hf : port.Fits w f) (hy : m.Core C Y) {T} (hj : IsJet l m port w f C Y T) :
    J w f C Y = T :=
  (h.lim hf hy).unique' ((h.isJet_iff hf).mp hj)

theorem rank (hf : port.Fits w f) (hy : m.Core C Y) :
    rk (J w f C Y) = rk (D w f C) + r * rk Y := (h.criterion hf hy).rank

theorem gap_le (hf : port.Fits w f) (hy : m.Core C Y) (hz : m.Core C Z) :
    gap (J w f C Y) (J w f C Z) ≤ r * gap Y Z :=
  (h.lim hf hy).bound (h.lim hf hz)

theorem mono (hf : port.Fits w f) (hy : m.Core C Y) (hz : m.Core C Z) (hle : Y ≤ Z) :
    J w f C Y ≤ J w f C Z :=
  gap_nonpos.mp ((h.gap_le hf hy hz).trans (by rw [gap_eq_zero.mpr hle, mul_zero]))

theorem approx_le (hf : port.Fits w f) (hy : m.Core C Y)
    (hp : p ∈ t.uses) (hw : w ≤ u) (hu : 0 ≤ u) :
    V w f C Y p u ≤ J w f C Y := by
  simpa using (h.criterion hf hy).bound _ hy _ hp _ hw hu

theorem D_jet (hf : port.Fits w f) (hy : m.Core C Y) : D w f C ≤ J w f C Y := by
  obtain ⟨p,hp⟩ := h.usa
  exact (h.D_approx hf hp (le_max_left w 0) C Y).trans
    (h.approx_le hf hy hp (le_max_left ..) (le_max_right ..))

theorem eventually_eq (hf : port.Fits w f) (hp : p ∈ t.uses) (hy : Deep m C Y) :
    ∀ᶠ u in atTop, J w f C Y = V w f C Y p u :=
  (h.full hf hp hy).mono fun _ hx => (h.lim hf hy.1).unique hx.lim

theorem image_le (hf : port.Fits w f) (hy : m.Core C Y) (hw : 0 ≤ w) :
    B w f C Y ≤ J w f C Y := by
  obtain ⟨p,hp⟩ := h.usa
  have := h.approx_le hf hy hp le_rfl hw
  rwa [approx, Port.radG_self h.tape hf.valid hp, tMap_aid, Mor.aid_pull] at this

theorem image_eq (hf : port.Fits w f) (hy : m.Core C Y)
    (hk : SlopeLower C Y k) (hw : 0 ≤ w) (hk' : f.mass ≤ w + k) :
    B w f C Y = J w f C Y :=
  eq_of_le_of_rk_ge (h.image_le hf hy hw) (by
    rw [h.rank hf hy, ← h.base_rk hw hf hy hk hk', add_sub_cancel ..])

theorem core_dense (hy : m.Core C Y) : ∃ Z : ℕ → C.Cut, Tendsto Z atTop (𝓝 Y) ∧
    ∀ n, m.Code C (Z n) ∧ C.d Y ≤ C.d (Z n) ∧ ∃ k, SlopeLower C (Z n) k := by
  obtain ⟨Z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (Deep.dense h.opt hy)
  exact ⟨Z,ht,fun n => ⟨(hz n).1.code, (hz n).2, (hz n).1.2⟩⟩

theorem tendsto (hf : port.Fits w f) (hy : m.Core C Y) {Z : ℕ → C.Cut}
    (ht : Tendsto Z atTop (𝓝 Y)) (hz : ∀ n, m.Core C (Z n)) :
    Tendsto (fun n => J w f C (Z n)) atTop (𝓝 (J w f C Y)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (h.lim hf (hz n)).dist_le (h.lim hf hy)) ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (h.diag hf C).r

theorem seq (hy : m.Core C Y) : ∃ Z : ℕ → C.Cut, (∀ n, Deep m C (Z n)) ∧
    Tendsto Z atTop (𝓝 Y) ∧ ∀ {P₀ : Port L} {w f}, P₀.Fits w f →
      Tendsto (fun n => jet l m P₀ w f C (Z n)) atTop (𝓝 (jet l m P₀ w f C Y)) := by
  obtain ⟨Z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (Deep.dense h.opt hy)
  exact ⟨Z,fun n => (hz n).1, ht, fun hf => h.tendsto hf hy ht fun n => (hz n).1.1⟩

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
