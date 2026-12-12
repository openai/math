module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeGauge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Geometric
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Archimedean realization theory

Basic facts on filtrations in coordinates and interface to mixed Hodge
structures on cell cohomology.

`MumfordTate.ArchTheory` is an assembly endpoint. Provides naturality
`archRule_natural K`, frame formulas including W and F, and applicability
of archimedean geometric results to cells over algebraic fields.
-/

@[expose] public section
noncomputable section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Groups MumfordTate

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ}
  {n : Type} [Fintype n] (r : X.Frames s i n)
  (K : IntermediateField ℚ ℂ)

namespace Cell.Frames

/-- Weight filtration in rational coordinates. -/
def WQ (w : ℤ) : Submodule ℚ (n → ℚ) :=
  (X.W s ℚ i w).comap r.b.equivFun.symm.toLinearMap

/-- Hodge filtration in de Rham coordinates over the field of geometry. -/
def FD (p : ℤ) : Submodule k (n → k) :=
  (X.FD i p).comap r.d.equivFun.symm.toLinearMap

lemma mem_WQ (v w) : v ∈ r.WQ w ↔ r.b.equivFun.symm v ∈ X.W s ℚ i w := Iff.rfl

lemma mem_FD (v p) : v ∈ r.FD p ↔ r.d.equivFun.symm v ∈ X.FD i p := Iff.rfl

lemma b_mem_WQ (x w) : r.b.equivFun x ∈ r.WQ w ↔ x ∈ X.W s ℚ i w := by
  rw [mem_WQ, LinearEquiv.symm_apply_apply]

lemma d_mem_FD (x p) : r.d.equivFun x ∈ r.FD p ↔ x ∈ X.FD i p := by
  rw [mem_FD, LinearEquiv.symm_apply_apply]

lemma B_vecMap (v) :
    r.B (vecMap (algebraMap ℚ ℂ) v) =
      X.castB _ _ ℚ ℂ (r.b.equivFun.symm v) := by
  obtain ⟨x,rfl⟩ := r.b.equivFun.surjective v
  rw [LinearEquiv.symm_apply_apply]
  exact r.B_repr x

lemma D_vecMap (v) :
    r.D (vecMap s v) = X.period s i (r.d.equivFun.symm v) := by
  obtain ⟨x,rfl⟩ := r.d.equivFun.surjective v
  rw [LinearEquiv.symm_apply_apply]
  exact r.D_repr x

section
variable [Geo.Comparison] [DecidableEq n]

omit [DecidableEq n] in
lemma vecSpan_FD (p : ℤ) :
    vecSpan s (r.FD p) = (X.F s i p).comap r.D :=
  (isBC_vecMap _).spanMap_comap (PeriodBC.bc ..) (fun v => r.D_vecMap v) (X.FD i p)

lemma arch_dRSub_F (p : ℤ) :
    (r.arch K).dRSub (r.F p) = vecSpan s (r.FD p) := by
  rw [vecSpan_FD]
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [Submodule.mem_comap, mulVecLin_apply, arch_P, D_period]
    exact hu
  · intro hv
    exact ⟨_, (mem_F ..).mpr (by rw [B_period_inv]; exact hv), by simp [arch_P, mulVec_mulVec]⟩

end
end Cell.Frames

namespace MumfordTate

/-- Opposition in coordinates. -/
class FrameMixed : Prop extends Geo.Comparison where
  mixed {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ}
    {n : Type} [Fintype n] (r : X.Frames s i n) :
    (∀ w, vecSpan (algebraMap ℚ ℂ) (r.WQ w) = r.W w) ∧
    IsOpposed r.W r.F (fun q => conjSub (r.F q))

/-- Naturality and applicability. -/
class ArchTheory : Prop extends FrameMixed, EmptyNatural, Cell.ForgetToQ where
  hod_natural (x : HT) : (FrameOp.hod x).Natural ⊤

theorem archRule_natural [ArchTheory] : (archRule K).Natural :=
  .of_slot fun x => (ArchTheory.hod_natural x).mono le_top

end MumfordTate

namespace Cell.Frames

section
variable [FrameMixed]

lemma vecSpan_WQ (w : ℤ) :
    vecSpan (algebraMap ℚ ℂ) (r.WQ w) = r.W w :=
  (FrameMixed.mixed r).1 w

lemma defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (r.W w)) := by
  rw [← vecSpan_WQ]
  exact definedOver_vecSpan _

lemma opposed : IsOpposed r.W r.F (fun q => conjSub (r.F q)) :=
  (FrameMixed.mixed r).2

variable [DecidableEq n]

/-- Rational mixed Hodge structure on framed cell cohomology. -/
def mhs : MHS n where
  W := r.W
  F := r.F
  defined_W := r.defined_W
  opposed := r.opposed

lemma mhs_W : r.mhs.W = r.W := rfl
lemma mhs_F : r.mhs.F = r.F := rfl
lemma mhs_action : r.mhs.action = r.hod := rfl

variable {K} in
theorem arch_hasMHS (hs : LandsIn s K) : (r.arch K).HasMHS id r.mhs where
  act _ := rfl
  defined p := by
    rw [mhs_F, arch_dRSub_F]
    exact (vecSpan_vecSpan hs.lift (algebraMap K ℂ) _ : _ = vecSpan s (r.FD p)) ▸
      definedOver_vecSpan _

lemma hsys_hasMHS (hs : LandsIn s qbar) : r.hsys.HasMHS id r.mhs :=
  r.arch_hasMHS hs

lemma arch_W : (r.arch K).W id = r.W :=
  (r.arch_hasMHS .top).W_eq

lemma arch_F : (r.arch K).F id = r.F :=
  (r.arch_hasMHS .top).F_eq

lemma arch_FdR (p) : (r.arch K).FdR id p = vecSpan s (r.FD p) := by
  rw [RSys.FdR, arch_F, arch_dRSub_F]

lemma hsys_W : r.hsys.W id = r.W := r.arch_W _
lemma hsys_F : r.hsys.F id = r.F := r.arch_F _
lemma hsys_FdR (p) : r.hsys.FdR id p = vecSpan s (r.FD p) := r.arch_FdR _ _

end

variable {K} [DecidableEq n] [ArchTheory]

theorem arch_geometric (hK : K ≤ qbar) (hs : LandsIn s K) :
    ArchGeometric K (r.arch K) :=
  (archRule_natural K).geometric hK hs r

theorem hsys_geometric (hs : LandsIn s qbar) : HGeometric r.hsys :=
  r.arch_geometric le_rfl hs

lemma reads_arch (hs : LandsIn s K) :
    RSys.Reads ((archRule K).reader s) (X.gsys s i r.b) (r.arch K) :=
  (archRule_natural K).reads hs r

lemma reads_hsys (hs : LandsIn s qbar) :
    RSys.Reads ((archRule qbar).reader s) (X.gsys s i r.b) r.hsys :=
  r.reads_arch hs

lemma gl_hodgeGauge (x : HT) :
    (hodgeGauge s x).gl X i r.b = r.hod x :=
  (archRule_natural ⊤).slot .top x r

lemma gl_jumpGauge (hs : LandsIn s K) {σ : GalC} (hσ : Fixes σ K) :
    (jumpGauge s σ).gl X i r.b = r.period⁻¹ * twist σ r.period :=
  (archRule_natural K).jump hs hσ r

lemma gsys_hasMHS : (X.gsys s i r.b).HasMHS (hodgeGauge s) r.mhs where
  act := r.gl_hodgeGauge
  defined _ := GSys.defined_top _

lemma gsys_W : (X.gsys s i r.b).W (hodgeGauge s) = r.W :=
  r.gsys_hasMHS.W_eq

lemma gsys_F : (X.gsys s i r.b).F (hodgeGauge s) = r.F :=
  r.gsys_hasMHS.F_eq

end Cell.Frames
end OAI.NumberTheory.Transcendence
