module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Bench.JetForms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Tape jets are core cuts and translate naturally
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
local notation "portT" => Port.tape

local notation "D" => Port.tape.D l
local notation "J" => jet l m portT
local notation "B" => baseImage l m portT
local notation "V" => approx l m portT
local notation "Γ" => KernelSource.sections (jetSource l) m
local notation "r" => t.mult * f.mass

omit h [Ambient R] in
theorem base_tape (w f C Y) :
    B w f C Y = Γ w C Y ⊔ (tLeft C.gen).sub (l.kernel w f) := by
  rw [baseImage, Port.evG_tape, tMap_aid, Mor.aid_push]; rfl

theorem core_approx (hy : m.Core C Y) (hw : 0 ≤ w) (hu : 0 ≤ u) (p f z) :
    m.Core (C.tensor (t.T w)) (V w f C Y p u) ∧
    m.act (C.tensor (t.T w)) z (V w f C Y p u) = V w (f.right z) C Y p u := by
  have hn {w} (hw : 0 ≤ w) : (C.tensor (t.T w)).Neutral :=
    hy.neutral.tensor (h.good.source.neutral hw)
  have hg := h.sec.clear_sections hu hy
  have hf := h.sec.core_ker hu f
  have h₁ := h.act.core_clear (hn hu) hg
  have h₂ := h.act.core_tLeft hf hy.neutral
  have h₃ := h.act.core_sup h₁ h₂
  have hi : (C.tensor (t.T w)).Integral (C.tensor (t.T u)) (C.gen ◁ₐ t.radTG p w u) :=
    C.integral_aid.tensor (Bundle.integral_map ..)
  rw [approx, approx, base_tape, base_tape]
  refine ⟨h.act.core_pull h₃ (hn hw) hi, ?_⟩
  refine (h.act.act_pull h₃ (hn hw) hi z).trans ?_
  rw [h.act.act_sup h₁ h₂,
    h.act.act_clear (hn hu) hg, h.act.act_tLeft hf hy.neutral, h.sec.act_ker hu]
  rfl

theorem core_act (hy : m.Core C Y) (hf : (@Port.tape L).Fits w f) (z : TimeGroup G) :
    m.Core (C.tensor (t.T w)) (J w f C Y) ∧
    m.act (C.tensor (t.T w)) z (J w f C Y) = J w (f.right z) C Y := by
  obtain ⟨Z,hz,-,ht⟩ := h.seq hy
  obtain ⟨p,hp⟩ := h.usa
  have hf' : (@Port.tape L).Fits w (f.right z) := by
    change (f.right z).mass ≤ w
    rw [Profile.mass_right]; exact hf
  have s (n) : m.Core (C.tensor (t.T w)) (J w f C (Z n)) ∧
      m.act (C.tensor (t.T w)) z (J w f C (Z n)) = J w (f.right z) C (Z n) := by
    obtain ⟨u,hu,he,he'⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((h.eventually_eq hf hp (hz n)).and (h.eventually_eq hf' hp (hz n)))).exists
    rw [he, he']
    exact h.core_approx (hz n).1 hf.valid hu p f z
  have hc := (h.act.closed (C.tensor (t.T w))).mem_of_tendsto (ht hf)
    (Eventually.of_forall fun n => (s n).1)
  refine ⟨hc, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr
    ((tendsto_iff_dist_tendsto_zero.mp (ht hf)).congr ?_)) (ht hf')⟩
  intro n
  rw [← (s n).2]
  exact (h.act.dist_act (s n).1 hc z).symm

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
