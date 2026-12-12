module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGamma
import OAI.NumberTheory.Transcendence.Deep.Leading.Criterion
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeBounds

/-! # Archimedean Tate and mixed Hodge property -/

public section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell Groups

class ArchTateTheory : Prop extends ArchTheory, Gm.PeriodDlog, Geo.LogGammaInj

theorem ArchTateTheory.assemblyStep [ArchTheory] [GmPeriodDlog] [Geo.LogGammaInj] :
    ArchTateTheory where

variable {K : IntermediateField ℚ ℂ} {k : Type} [Field k] {s : k →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]

theorem ArchGeometric.isMHS [FrameMixed] {X : RSys K HT n}
    (hx : ArchGeometric K X) : X.IsMHS id := by
  refine RSys.Pred.generate_le ?_ (RSys.tensorClosed_isMHS K id) _ _ _ _ hx
  rintro _ _ _ _ ⟨X,i,r,rfl⟩
  exact (r.arch_hasMHS .rat).isMHS

theorem HGeometric.isMHS [FrameMixed] {X : HSys n}
    (hx : HGeometric X) : X.IsMHS id :=
  ArchGeometric.isMHS hx

theorem isMHS_gauge [ArchTheory] {X : GSys s n}
    (hx : IsNori s X) : X.IsMHS (hodgeGauge s) := by
  refine RSys.Pred.generate_le ?_ (RSys.tensorClosed_isMHS _ _) _ _ _ _ hx
  rintro _ _ _ _ ⟨X,i,b,rfl⟩
  exact (Frames.ofB b).gsys_hasMHS.isMHS

variable [ArchTateTheory] (s K)

theorem gm_frames_mhs : (Gm.frames s).mhs = MHS.step Unit 1 := by
  refine MHS.eq_step_of_F _ ?_ ?_
  · have e : (single (Gm k)).FD 1 1 = ⊤ := by
      apply top_unique
      rw [← Gm.span_dlogD s]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Gm.dlogD_mem_FD _))
    rw [Frames.mhs_F, Frames.F, F, e, (isBC_period ..).spanMap_top, Submodule.comap_top]
  · rw [Frames.mhs_F, Frames.F, F_eq_bot_of_lt, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr (Gm.frames s).bijective_B.injective]
    exact fun _ => show (1 : ℤ)-0 < 2 from by decide

lemma gm_frames_hod (x : HT) :
    gl1 ((Gm.frames s).hod x) = x.1 * x.2 := by
  rw [← Frames.mhs_action, gm_frames_mhs]
  apply Units.ext
  rw [gl1_val, MHS.step_action]
  simp [hodgeChar_apply]

lemma chi_hodgeGauge (x : HT) :
    (hodgeGauge s x).chi = (x.1 : ℂ) * x.2 := by
  rw [← GSys.lefschetz_gl1, GSys.lefschetz, ← Gm.frames_b, gsys_T,
    Frames.gl_hodgeGauge, gm_frames_hod]
  rfl

theorem gm_frames_arch :
    (Gm.frames s).arch K = (archTate K).dual := by
  refine RSys.ext ?_ (funext fun x => gl1.injective ?_)
  · rw [Frames.arch_P, Gm.frames_period, RSys.dual_P, glDual_unit]
    rfl
  · rw [Frames.arch_T, gm_frames_hod, RSys.dual_T, glDual_unit, map_inv,
      gl1_archTate_T, inv_inv]

theorem gm_frames_hsys : (Gm.frames s).hsys = hTate.dual :=
  gm_frames_arch ..

theorem gm_dual_arch :
    ((Gm.frames s).arch K).dual = archTate K := by rw [gm_frames_arch]; rfl

theorem gm_dual_hsys : (Gm.frames s).hsys.dual = hTate :=
  gm_dual_arch ..

theorem geometric_archTate : ArchGeometric K (archTate K) := by
  rw [← gm_dual_arch K (algebraMap ℚ ℂ)]
  exact .dual ((archRule K).geometric_rat _)

theorem geometric_hTate : HGeometric hTate :=
  geometric_archTate _

variable {s K}

theorem reads_archTate (hs : LandsIn s K) :
    RSys.Reads ((archRule K).reader s) (GSys.tate s) (archTate K) := by
  rw [← gm_dual_arch K s]
  exact ((Gm.frames s).reads_arch hs).dual

theorem reads_hTate (hs : LandsIn s qbar) :
    RSys.Reads ((archRule qbar).reader s) (GSys.tate s) hTate :=
  reads_archTate hs

theorem gauge_tateAction : (GSys.tate s).TateAction (hodgeGauge s) := by
  intro x
  apply Units.ext
  rw [GSys.tate_gl1, chi_hodgeGauge, Units.val_inv_eq_inv_val]
  rfl

lemma chi_jumpGauge (hs : LandsIn s K) {σ : GalC} (hσ : Fixes σ K) :
    (jumpGauge s σ).chi = tatePeriod / σ tatePeriod := by
  rw [← GSys.lefschetz_gl1, GSys.lefschetz, ← Gm.frames_b, gsys_T,
    Frames.gl_jumpGauge _ hs hσ, Gm.frames_period, inv_inv, map_mul,
    gl1.apply_symm_apply]
  rw [Units.val_mul, gl1_val]
  change _ * σ ((gl1.symm tatePeriodUnit)⁻¹ () ()) = _
  rw [← gl1_val, map_inv, gl1.apply_symm_apply, Units.val_inv_eq_inv_val, map_inv₀, div_eq_mul_inv]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate
