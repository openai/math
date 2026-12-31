module

public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Hush
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.Calibration.Directions
import OAI.NumberTheory.Langlands.MassBasic

/-!
# A space of recurring charges

The fixed charge plays two roles: as the current charge to be
approximated, and on each faster copy as its own witness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Langlands

open _root_.CategoryTheory _root_.Filter Topology Langlands.DG

variable {ι I : Type} {L : Lab ι} (V : Venue L)

abbrev ReplayArrow (U : UFrame I) := V.C ⟶ (mix U (fun _ => V)).C

variable {U : UFrame I}
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

/-- Curtain membership, and being returned from faster copies. -/
def refrain (e : Performance V.C N) (f : V.ReplayArrow U) :
    Submodule ℂ (V.C.Obj → ℂ) where
  carrier := {p | p ∈ V.curtain e ∧
    ∀ (X) (Y : (Catalog.family U (fun _ => V)).bup.pre.Obj),
      Nonempty (f.obj X ≅ (Catalog.family U (fun _ => V)).bup.ob Y) →
      Tendsto (fun i => p (Y.1 i)) U.f (𝓝 (p X))}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => tendsto_const_nhds⟩
  add_mem' a b := ⟨Submodule.add_mem _ a.1 b.1, fun _ _ h => (a.2 _ _ h).add (b.2 _ _ h)⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun _ _ h => (a.2 _ _ h).const_smul c⟩

variable {V} {e : Performance V.C N} {f : V.ReplayArrow U}
  {z : ι → ℂ} {p : V.C.Obj → ℂ}

variable [TensorMeasured N] [Law.Calc]

theorem cap_curtain (hz : z ∈ L.tube) (h : p ∈ V.curtain e) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, ‖p X‖ ≤ K * (V.P.price z).mass X := by
  obtain ⟨r, a⟩ := (Calibration.vector_of_dir (h z hz).1).bound
  obtain ⟨s, b⟩ := (Calibration.vector_of_dir (h z hz).2).bound
  refine ⟨max (r+s) 1, by positivity, fun X => ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (a X) (b X)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) ((V.P.price z).mass_nonneg X)

variable (v : V.Staffed)
include v

theorem funds_curtain (hz : z ∈ L.tube) (h : p ∈ V.curtain e) :
    ∃ K, V.Funds z K p := by
  obtain ⟨K, _, b⟩ := cap_curtain hz h
  refine ⟨K, fun X => ?_⟩
  rw [v.bench.fare_eq hz X]
  exact b X

theorem refrain_closed [CurtainLaw N] [BookLaw]
    (hz : z ∈ L.tube) (fest : V.Festive e) (ci : U.CI)
    (ap : ∀ ε : ℝ, 0 < ε → ∃ q ∈ V.refrain e f, V.Funds z ε (p - q)) :
    p ∈ V.refrain e f := by
  have hz' := L.tube_subset_ctube hz
  constructor
  · refine closed_of_funded (fun X => (V.P.fare z X).m)
      (fun X => (v.bench.fare_basic hz' X).nonneg) (fun _ => funds_curtain v hz)
      (CurtainLaw.closed v fest z hz) ?_
    intro ε hε
    obtain ⟨q, ⟨a, -⟩, b⟩ := ap ε hε
    exact ⟨q, a, b⟩
  · intro X Y i
    have crew : Crew U (fun _ => V) := ⟨ci, v.finite, _, .of_forall fun _ => v.bench⟩
    have t := (crew.stock.inPrint.fare hz' Y).fare_m
    have bd {g : I → ℝ} {y : ℝ} (h : Tendsto g U.f (𝓝 y)) : ∃ B, ∀ᶠ j in U.f, g j < B :=
      ⟨y + 1, h.eventually (gt_mem_nhds (by linarith))⟩
    obtain ⟨B, ht⟩ := bd t
    refine tendsto_of_funded (fun j => Y.1 j) X (fun x => (V.P.fare z x).m) B ?_ ?_
    · filter_upwards [ht] with j hj
      rw [Catalog.bid_family] at hj
      exact hj.le
    intro ε hε
    obtain ⟨q, ⟨-, a⟩, b⟩ := ap ε hε
    exact ⟨q, a X Y i, b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
