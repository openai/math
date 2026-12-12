module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp

/-!
# Basic full realization facts

`RealizationKit` assembles some cohomology results.

`SysFacts pp` bundles naturality and normalization results on full
realizations over an algebraic field, depending on p-adic comparison
(but not filtered or integral comparison). Use alongside `RealizationKit`.

Some facts are independent even of comparison properties, such as
the étale and mixed Hodge properties.
-/

public section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence

open Groups Deep

namespace MumfordTate

class RealizationKit : Prop extends ArchTateTheory, ArtinKit, Cell.EtActionFacts

theorem RealizationKit.assemblyStep [ArchTateTheory] [ArtinKit] [Cell.EtActionFacts] :
    RealizationKit where

class SysFacts (pp : PP) : Prop extends pp.Basic where
  pad_natural (p : Nat.Primes) (ι) : (FrameOp.pad pp p ι).Natural qbar
  gm [RealizationKit] :
    (Gm.frames (algebraMap ℚ ℂ)).sys pp ⊥ = tateSys.dual

theorem sysRule_natural [RealizationKit] (pp : PP) [SysFacts pp] {K} (hK : K ≤ qbar) :
    (sysRule pp K).Natural := by
  apply FrameRule.Natural.of_slot
  intro i
  cases i with
  | hod x => exact (ArchTheory.hod_natural x).mono le_top
  | et p σ => exact FrameOp.et_natural p hK σ
  | pad p ι => exact (SysFacts.pad_natural p ι).mono hK

end MumfordTate

open MumfordTate

variable {k : Type} [Field k] {s : k →+* ℂ}
  {n : Type} [DecidableEq n] [Fintype n]

namespace Cell.Frames

variable {X : Cell (SchFT k)} {i : ℤ}
  (r : X.Frames s i n) (pp : PP) (K : IntermediateField ℚ ℂ)

lemma sys_ppD (p ι) : (r.sys pp K).ppD p ι = r.pPeriod pp p ι :=
  (r.sys pp K).ppD_eq _ _ (r.sys_pp pp K p ι).symm

section
variable [FrameMixed]

variable {K} in
theorem sys_hasMHS (hs : LandsIn s K) : (r.sys pp K).HasMHS RI.hod r.mhs :=
  ⟨fun _ => rfl, (r.arch_hasMHS hs).defined⟩

lemma sys_W : (r.sys pp K).W RI.hod = r.W := r.arch_W K

lemma sys_F : (r.sys pp K).F RI.hod = r.F := r.arch_F K

lemma sys_FdR (p) : (r.sys pp K).FdR RI.hod p = vecSpan s (r.FD p) :=
  r.arch_FdR K p

end

variable {K}

theorem sys_etale [ArtinKit] [EtActionFacts] (hs : LandsIn s qbar) (hsK : LandsIn s K) :
    (r.sys pp K).Etale := by
  have fix (σ : GK K) (a) : σ.val (hs.lift a) = hs.lift a :=
    (mem_GK K).mp σ.2 _ (hsK.mem a)
  refine .mk' ?_ ?_ (fun p =>
    ⟨_, EtActionFacts.continuous_etTrans X hs hsK p r.b, fun _ => rfl⟩)
  · intro p
    rw [sys_rho, etTransC, Subgroup.coe_one, etTrans_one X _ hs, map_one]
  · intro p σ τ
    simp only [sys_rho, etTransC, Subgroup.coe_mul]
    rw [X.etTrans_mul p hs hs hs (fix τ) (fix σ) r.b r.b r.b, map_mul]

variable [RealizationKit] [SysFacts pp]

theorem sys_geometric (hK : K ≤ qbar) (hs : LandsIn s K) :
    GeometricAt pp K (r.sys pp K) :=
  (sysRule_natural pp hK).geometric hK hs r

theorem reads_sys (hK : K ≤ qbar) (hs : LandsIn s K) :
    RSys.Reads ((sysRule pp K).reader s) (X.gsys s i r.b) (r.sys pp K) :=
  (sysRule_natural pp hK).reads hs r

lemma gl_padGauge (hs : LandsIn s qbar) (p ι) :
    (padGauge pp s p ι).gl X i r.b = r.period⁻¹ * r.pPeriodC pp p ι :=
  (sysRule_natural pp le_rfl).slot hs (.pad p ι) r

end Cell.Frames

namespace MumfordTate

variable {pp : PP} {K : IntermediateField ℚ ℂ}

theorem GeometricAt.isMHS [FrameMixed] {X : Sys K n} (hx : GeometricAt pp K X) :
    X.IsMHS RI.hod := by
  refine RSys.Pred.generate_le ?_ (RSys.tensorClosed_isMHS K RI.hod) _ _ _ _ hx
  rintro _ _ _ _ ⟨X,i,r,rfl⟩
  exact (r.sys_hasMHS pp .rat).isMHS

theorem GeometricAt.etale [ArtinKit] [Cell.EtActionFacts]
    {X : Sys K n} (hx : GeometricAt pp K X) : X.Etale := by
  refine RSys.Pred.generate_le ?_ RSys.Etale.tensorClosed _ _ _ _ hx
  rintro _ _ _ _ ⟨X,i,r,rfl⟩
  exact r.sys_etale pp .rat .rat

theorem Geometric.isMHS [FrameMixed] [NumberField K] {X : Sys K n}
    (hx : Geometric pp K X) : X.IsMHS RI.hod :=
  GeometricAt.isMHS hx

theorem Geometric.etale [ArtinKit] [Cell.EtActionFacts] [NumberField K] {X : Sys K n}
    (hx : Geometric pp K X) : X.Etale :=
  GeometricAt.etale hx

variable (pp) [RealizationKit] [SysFacts pp]

theorem gm_dual_sys_rat :
    ((Gm.frames (algebraMap ℚ ℂ)).sys pp ⊥).dual = tateSys := by
  rw [SysFacts.gm]; rfl

theorem gm_frames_sys (hK : K ≤ qbar) (hs : LandsIn s K) :
    (Gm.frames s).sys pp K = (tateSys.base bot_le).dual := by
  refine ((sysRule_natural pp hK).gm_frames hs).trans ?_
  simpa only [Cell.Frames.base_sys, RSys.base_dual] using
    congrArg (fun x : Sys ⊥ Unit => x.base (show ⊥ ≤ K from bot_le))
      (SysFacts.gm (pp := pp))

theorem gm_dual_sys (hK : K ≤ qbar) (hs : LandsIn s K) :
    ((Gm.frames s).sys pp K).dual = tateSys.base bot_le := by
  rw [gm_frames_sys pp hK hs]; rfl

theorem geometric_tateSys : Geometric pp ⊥ tateSys := by
  rw [← gm_dual_sys_rat pp]
  exact .dual ((sysRule pp ⊥).geometric_rat _)

theorem reads_tateSys (hK : K ≤ qbar) (hs : LandsIn s K) :
    RSys.Reads ((sysRule pp K).reader s) (GSys.tate s) (tateSys.base bot_le) := by
  rw [← gm_dual_sys pp hK hs]
  exact ((Gm.frames s).reads_sys pp hK hs).dual

theorem reads_tateSys_bot (hs : LandsIn s ⊥) :
    RSys.Reads ((sysRule pp ⊥).reader s) (GSys.tate s) tateSys := by
  simpa only [RSys.base_refl] using reads_tateSys pp bot_le hs

end MumfordTate
end OAI.NumberTheory.Transcendence
