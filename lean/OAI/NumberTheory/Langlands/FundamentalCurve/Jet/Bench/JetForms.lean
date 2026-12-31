module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Bench.Diagonal
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Transport of generic jets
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

open scoped RankMetric

theorem rad (hf : port.Fits w f) (hy : m.Core C Y) (hp : p ∈ t.uses) (hle : w ≤ v) :
    (C.gen ◁ₐ port.radG t p w v).pull (J v f C Y) = J w f C Y := by
  obtain ⟨Z,hz,-,ht⟩ := h.seq hy
  refine tendsto_nhds_unique_of_eventuallyEq
    (((Mor.continuous_pull _).tendsto _).comp (ht (hf.up hle))) (ht hf)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨u,hu,hw,hv⟩ := ((eventually_ge_atTop v).and
    ((h.eventually_eq hf hp (hz n)).and (h.eventually_eq (hf.up hle) hp (hz n)))).exists
  dsimp only [Function.comp_apply]
  rw [hw, hv, approx, approx, ← Mor.seq_pull, ← wl_seq,
    Port.radG_trans h.tape hf.valid hp hle hu]

theorem res_base (hw : 0 ≤ w) (hf : port.Fits w f)
    (hle : port' ≤ port) (hf' : port'.Fits w f) (C Y) :
    (C.gen ◁ₐ port.resG port' t w).pull (baseImage l m port' w f C Y) = B w f C Y := by
  rw [baseImage, baseImage, ← Port.evG_res h.tape hw hle, wl_seq, Mor.seq_push,
    Mor.pull_sup_push, (h.pkt.resD hf hle hf' C).pull]

theorem res (hf : port.Fits w f) (hy : m.Core C Y)
    (hle : port' ≤ port) (hf' : port'.Fits w f) :
    (C.gen ◁ₐ port.resG port' t w).pull (jet l m port' w f C Y) = J w f C Y := by
  obtain ⟨Z,hz,-,ht⟩ := h.seq hy
  obtain ⟨p,hp⟩ := h.usa
  refine tendsto_nhds_unique_of_eventuallyEq
    (((Mor.continuous_pull _).tendsto _).comp (ht hf')) (ht hf)
    (Eventually.of_forall fun n => ?_)
  obtain ⟨u,hwu,hu,hu₁,hu₂⟩ := ((eventually_ge_atTop w).and ((eventually_ge_atTop 0).and
    ((h.eventually_eq hf hp (hz n)).and (h.eventually_eq hf' hp (hz n))))).exists
  dsimp only [Function.comp_apply]
  rw [hu₁, hu₂, approx, approx, ← Mor.seq_pull, ← wl_seq,
    ← Port.radG_res h.tape hf.valid hp hle hwu, wl_seq, Mor.seq_pull,
    h.res_base hu (hf.up hwu) hle (hf'.up hwu)]

theorem D_anti (hw : port.Valid w) (ha : a ≤ f) (C : R.Bundle) : D w f C ≤ D w a C :=
  (tLeft C.gen).sub_mono (h.pkt.anti hw ha)

theorem restrict' (hf : port.Fits w f) (hy : m.Core C Y) (ha : port.Fits w a)
    (hle : ∀ u ≥ w, D u f C ≤ D u a C) :
    J w f C Y ⊔ D w a C = J w a C Y := by
  obtain ⟨Z,hz,-,ht⟩ := h.seq hy
  obtain ⟨p,hp⟩ := h.usa
  refine tendsto_nhds_unique_of_eventuallyEq
    ((ht hf).sup_nhds tendsto_const_nhds) (ht ha) (Eventually.of_forall fun n => ?_)
  obtain ⟨u,hwu,hu₁,hu₂⟩ := ((eventually_ge_atTop w).and
    ((h.eventually_eq hf hp (hz n)).and (h.eventually_eq ha hp (hz n)))).exists
  dsimp only
  rw [hu₁, hu₂, approx, approx, ← (h.pkt.radD ha hp hwu C).pull,
    ← (h.pkt.radD hf hp hwu C).pull_sup (le_base ..) (hle _ hwu), baseImage, baseImage,
    sup_assoc, sup_eq_right.mpr (hle _ hwu)]

theorem restrict (hf : port.Fits w f) (hy : m.Core C Y) (hle : a ≤ f) :
    J w f C Y ⊔ D w a C = J w a C Y :=
  h.restrict' hf hy (hf.mono hle) fun _ huw => h.D_anti (hf.up huw).valid hle C

theorem congr (hf : port.Fits w f) (hy : m.Core C Y) (ha : port.Fits w a)
    (hd : dist f a = 0) : J w f C Y = J w a C Y := by
  have e (u) (hu : w ≤ u) : D u f C = D u a C := by
    have ef : port.F l u f = port.F l u a := by
      simpa [hd] using h.pkt.dist_le (hf.up hu).valid f a
    rw [Port.D, Port.D, ef]
  rw [← h.restrict' hf hy ha (fun u hu => (e u hu).le),
    ← e w le_rfl, sup_eq_left.mpr (h.D_jet hf hy)]

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
