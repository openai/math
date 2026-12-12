module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization
import Mathlib.LinearAlgebra.Trace

/-!
# Horizontal flag criterion; algebraic subbundle API

Uses/adapts earlier work particularly RSys, Hodge, and
IteratedPeriods.FiltrationProjectors and the related closure arguments.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix Module

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

-- Cf the Hodge number arguments for iterated periods.
section

variable {A : Type} [CommRing A] {r : Matrix n n A} (h : IsIdempotentElem r)
  {F : Type} [Field F]

include h

lemma fiber_trace (x : A →+* F) :
    x r.trace = ((r.map x).rank : F) := by
  rw [AddMonoidHom.map_trace, ← trace_toLin'_eq]
  have m : IsIdempotentElem (r.map x).toLin' :=
    (h.map x.mapMatrix).map Matrix.toLinAlgEquiv'
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr m).trace

variable [IsDomain A] [Algebra ℚ A]

lemma fiber_rank (x : A →+* F) :
    (r.map x).rank = (r.map (algebraMap A (FractionRing A))).rank := by
  have : CharZero F := charZero_of_injective_ringHom (x.comp (algebraMap ℚ A)).injective
  apply Nat.cast_injective (R := F)
  rw [← fiber_trace h x, ← map_natCast x]
  congr 1
  apply IsFractionRing.injective A (FractionRing A)
  rw [fiber_trace h, map_natCast]

end

theorem HodgeSystem.Horizontal.griff {X : HodgeSystem p H n} (h : X.Horizontal) : X.Griff := by
  intro g i v w d m
  rw [← d.deriv, ← fderiv_apply_one_eq_deriv]
  exact OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal.fderiv_mem (h g.pt 0 g.cont g.hol) (X.fiber _).opposed.antiF
    i v d.differentiableAt m 1

namespace Panel

open Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {X : Panel p H n} {i : ℤ} {r : Matrix n n H.A}

lemma Projector.rank (h : X.Projector i r) {F : Type} [Field F]
    (x : H.A →+* F) (s : H.Mark) :
    (r.map x).rank = finrank ℂ ((X.fiber s).F i) := by
  rw [fiber_rank h.idem, ← fiber_rank h.idem (H.eval s), h.flag]
  symm
  exact rank_mul_eq_right_of_isUnit_det (X.P s).val _
    ((isUnit_iff_isUnit_det _).mp (X.P s).isUnit)

lemma Projector.rank_F (h : X.Projector i r) (s t : H.Mark) :
    finrank ℂ ((X.fiber s).F i) = finrank ℂ ((X.fiber t).F i) :=
  (h.rank (H.eval s) s).symm.trans (h.rank (H.eval s) t)

lemma Sound.rank_F (h : X.Sound) (i) (s t : H.Mark) :
    finrank ℂ ((X.fiber s).F i) = finrank ℂ ((X.fiber t).F i) :=
  (h.alg i).elim fun _ hr => hr.rank_F s t

theorem Sound.horizontal (h : X.Sound) : X.toHodgeSystem.Horizontal := by
  intro E _ _ _ g x c a
  have hg : Glass g x := ⟨c, a⟩
  refine ⟨fun i => Eventually.of_forall fun y => (h.rank_F i _ _).le, ?_⟩
  intro i v m
  obtain ⟨r,hr⟩ := h.alg i
  change v ∈ (X.fiber (g x)).F i at m
  rw [hr.flag] at m
  obtain ⟨w,rfl⟩ := m
  let u (s) := ((X.P s).val * r.map (H.eval s)) *ᵥ w
  have hol : AnalyticAt ℂ (u ∘ g) x := by
    have b : AnalyticAt ℂ (fun y => (X.P (g y)).val * r.map (H.eval (g y))) x :=
      (h.analyticAt hg).op_mul (analyticAt_op_iff.mpr fun _ _ => a _)
    exact analyticAt_pi_iff.mpr fun j => Finset.analyticAt_fun_sum _ fun k _ =>
      (b.op_apply j k).fun_mul analyticAt_const
  have lift s : u s ∈ (X.fiber s).F i := by rw [hr.flag]; exact ⟨w,rfl⟩
  refine ⟨u ∘ g, ⟨hol, Eventually.of_forall fun y => lift _⟩, rfl, fun e => ?_⟩
  have := h.griff (hg.slice e) i _ _ (hg.slice_deriv e hol.differentiableAt)
    (Eventually.of_forall fun z => lift _)
  rw [hg.slice_zero] at this
  exact this

/-! ## Algebraic filtration -/

open scoped Kronecker

variable {m : Type} [DecidableEq m] [Fintype m]
  {Y : Panel p H m} {r' : Matrix m m H.A}

/-- The de Rham flag at a mark. -/
@[expose] def drape (X : Panel p H n) (s : H.Mark) (i : ℤ) : Submodule ℂ (n → ℂ) :=
  glSub (X.P s)⁻¹ ((X.fiber s).F i)

lemma flag_iff_drape (X : Panel p H n) (s i) (A : Matrix n n ℂ) :
    (X.fiber s).F i = ((X.P s).val * A).mulVecLin.range ↔
      X.drape s i = A.mulVecLin.range := by
  rw [drape, glSub_inv, OrderIso.symm_apply_eq, glSub_eq_map, mat_range_mul]

lemma Projector.range (h : X.Projector i r) (s : H.Mark) :
    (r.map (H.eval s)).mulVecLin.range = X.drape s i :=
  ((X.flag_iff_drape ..).mp (h.flag s)).symm

lemma rank_drape (X : Panel p H n) (s i) :
    finrank ℂ (X.drape s i) = finrank ℂ ((X.fiber s).F i) :=
  finrank_glSub ..

lemma anti_drape (X : Panel p H n) (s) : Antitone (X.drape s) :=
  fun _ _ h => (glSub _).monotone ((X.fiber s).opposed.antiF h)

lemma dual_drape (X : Panel p H n) (s i) :
    X.dual.drape s i = dotPerp (X.drape s (1 - i)) := by
  rw [drape, drape, dual_P, dual_toRail, HodgeSystem.dual_fiber, MHS.dual_F, dotPerp_glSub,
      _root_.map_inv]

lemma sum_drape (X : Panel p H n) (Y : Panel p H m) (s i) :
    (X.sum Y).drape s i = sumSub (X.drape s i) (Y.drape s i) := by
  rw [drape, drape, drape, sum_P, sum_toRail, HodgeSystem.sum_fiber, MHS.sum_F]
  ext v
  rw [mem_glSub, inv_inv, glSum_val, fromBlocks_mulVec, mem_sumSub, mem_sumSub,
    zero_mulVec, zero_mulVec, add_zero, zero_add, mem_glSub, mem_glSub, inv_inv, inv_inv]
  rfl

lemma tensor_drape (X : Panel p H n) (Y : Panel p H m) (s i) :
    (X.tensor Y).drape s i = convSub vecTensor (X.drape s) (Y.drape s) i := by
  rw [drape, tensor_P, tensor_toRail, HodgeSystem.tensor_fiber, MHS.tens_F, glSub_eq_map,
    glTens_inv_val]
  exact map_convSub (fun _ _ => kronecker_mulVec_vecTensor ..) _ _ _

lemma Map.strict (f : X.Map Y) (s i) :
    (X.drape s i).map (f.dR.map (H.eval s)).mulVecLin =
      (f.dR.map (H.eval s)).mulVecLin.range ⊓ Y.drape s i := by
  rw [drape, drape, ← msq_glSub_map (f.inv_comm s).symm,
    (f.morph s).triple.strictF (X.fiber s).opposed (Y.fiber s).opposed, OrderIso.map_inf,
    msq_glSub_range (f.inv_comm s).symm]

end Panel
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
