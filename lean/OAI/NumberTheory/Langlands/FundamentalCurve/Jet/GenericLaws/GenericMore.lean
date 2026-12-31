module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Continuity and comparison of jets

Convenience consequences of the generic API. In particular, invariance under a
change of level on a fixed tape that preserves the cut and section data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace GenericLaws

open CategoryTheory.Langlands

variable {l : t.Label G} {m : Sample P G} (h : GenericLaws l m)
variable {port : Port L} {w : ℝ} {f g : Profile G} {C : R.Bundle} {Y : C.Cut}

local notation "Core" => m.Core
local notation "Code" => m.Code
local notation "J" => jet l m port w
local notation "F" => port.F l

include h

theorem rank_jet (hf : port.Fits w f) (hy : Core C Y) :
    rk (J f C Y) = C.rank * (port.S t w).rank - t.mult * (C.rank - rk Y) * f.mass := by
  have hd : rk (port.D l w f C) = C.rank * rk (F w f) :=
    (tLeft_scales _).sb_mul (F w f)
  rw [(h.lift hf).rank hy, hd, h.packet.rank hf]
  ring

theorem dist_of_le (hf : port.Fits w f) (hy : Core C Y) (hg : g ≤ f) :
    dist (J f C Y) (J g C Y) =
      t.mult * (C.rank - rk Y) * (f.mass - g.mass) := by
  have hle : J f C Y ≤ J g C Y := le_sup_left.trans_eq ((h.lift hf).restrict hy hg)
  rw [dist_eq_rdist, rdist_of_le hle, h.rank_jet (hf.mono hg) hy, h.rank_jet hf hy]
  ring

theorem dist_le (hf : port.Fits w f) (hg : port.Fits w g) (hy : Core C Y) :
    dist (J f C Y) (J g C Y) ≤ t.mult * (C.rank - rk Y) * dist f g := by
  refine (dist_triangle_right _ _ (J (f ⊓ g) C Y)).trans_eq ?_
  rw [h.dist_of_le hf hy inf_le_left, h.dist_of_le hg hy inf_le_right,
    Profile.dist_eq_mass_sup_sub_inf, ← mul_add]
  exact congrArg _ (by linarith [Profile.mass_sup_add_mass_inf f g])

variable {ι : Type*} {u : Filter ι}

theorem tendsto_profile {F' : ι → Profile G} (hf : port.Fits w f)
    (hf' : ∀ᶠ i in u, port.Fits w (F' i)) (hy : Core C Y) (ht : Tendsto F' u (𝓝 f)) :
    Tendsto (fun i => J (F' i) C Y) u (𝓝 (J f C Y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hf'.mono fun _ hg => h.dist_le hg hf hy)
  simpa only [mul_zero] using
    ((tendsto_iff_dist_tendsto_zero.mp ht).const_mul (t.mult * (C.rank - rk Y)))

theorem tendsto_cut {Y' : ι → C.Cut} (hf : port.Fits w f)
    (hy : Core C Y) (hy' : ∀ᶠ i in u, Core C (Y' i)) (ht : Tendsto Y' u (𝓝 Y)) :
    Tendsto (fun i => J f C (Y' i)) u (𝓝 (J f C Y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (t.mult * f.mass)
  rw [mul_zero] at e
  exact e.congr' (hy'.mono fun _ hz => (h.dist_jet hf hz hy).symm)

theorem approx_eq (hf : port.Fits w f) (hy : Code C Y) {k}
    (hk : SlopeLower C Y k) {p w'} (hp : p ∈ t.uses) (hle : w ≤ w') (hw : 0 ≤ w')
    (hb : f.mass ≤ w' + k) :
    approx l m port w f C Y p w' = J f C Y := by
  unfold approx
  rw [(h.lift (hf.up hle)).image_eq hy hk hw hb]
  exact (h.lift hf).rad hy.core hp hle

variable {G' : Type} [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
  [BorelSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
  {l' : t.Label G'} {m' : Sample P G'} {f' : Profile G'}

/-- Invariance under changes preserving section and packet data. -/
theorem compare (h' : GenericLaws l' m') (hf : port.Fits w f)
    (hf' : port.Fits w f') (hy : Core C Y)
    (hm : f.mass = f'.mass)
    (hF : ∀ v, w ≤ v → F v f = port.F l' v f')
    (hc : ∀ Z, Core C Z → m'.Core C Z)
    (hs : ∀ Z, Core C Z → ∀ v, 0 ≤ v →
      (jetSource l).sections m v C Z =
      (jetSource l').sections m' v C Z) :
    J f C Y = jet l' m' port w f' C Y := by
  have hh := (h'.lift hf').isJet (hc Y hy)
  apply (h.lift hf).unique hy
  constructor
  · rw [hh.rank, hm, Port.D, Port.D, hF w le_rfl]
  · intro Z hz p hp v hle hv
    simp only [approx, baseImage, Port.D, hF v hle, hs Z hz v hv, hm]
    exact hh.bound Z (hc Z hz) p hp v hle hv

end GenericLaws
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
