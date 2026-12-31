module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Registrar.Layer
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
import OAI.NumberTheory.Langlands.ULPlan.Transfers.TotalTransfers

/-!
# Yearwise detector for cube tests

For diagonal arguments. Exactness (when bounded) is equivalent to the
vanishing in the limit of a single real fee. Crucially this fee only
depends, at each year, on the packets seen at that year. We use this
when varying a prefix. This is again a rank argument: compute deficit on
each layer, expressing it via four ranks; these converge year to limit
provided one can even present the differential using a finite sum, so we
first work with the same presentation in sequences and use functorial
transfer.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Cube
open scoped Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

namespace Registrar

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)

/-- Same as the Serre functor but with total default spelling on sequences. -/
@[implicit_reducible]
def send : AF P.Seq P.cat where
  obj x := P.totalObj fun i => P.eval i x
  map f := P.totalMap _ _ fun i => (P.eval i).map f
  map_aid x := Shuttle.total_aid (P.ok_eval x)
  map_seq {x y z} _ _ :=
    Shuttle.total_seq (P.ok_eval x) (P.ok_eval y) (P.ok_eval z) _ _
  map_add _ _ := Shuttle.total_add _ _

variable (U)
variable [∀ i, Measured (C i)] {n : ℕ} (X : Vtx n → (U.ranked C).Seq)
  (e : ∀ s t, Edge s t → Mor (X s) (X t))

def bill {D : Ac} [Abel D] [Measured D] (F : AF (U.ranked C).Seq D) :=
  debt (fun s => F (X s)) (fun s t g => F.map (e s t g))

theorem invoice :
    (∀ k, filed (fun s => send (U.ranked C) (X s))
      (fun s t g => (send (U.ranked C)).map (e s t g)) k) ↔
        Tendsto (fun i => bill U X e ((U.ranked C).eval i)) U.f (𝓝 0) := by
  have h : Tendsto (fun i => bill U X e ((U.ranked C).eval i)) U.f
      (𝓝 (bill U X e (send (U.ranked C)))) := by
    have H {a b : (U.ranked C).Seq} (f : Mor a b) :
        Tendsto (fun i => (len _).rk (((U.ranked C).eval i).map f)) U.f
          (𝓝 ((len _).rk ((send (U.ranked C)).map f))) :=
      (U.ranked_transfers C).totalMap _ _ ((U.ranked C).ok_eval a) ((U.ranked C).ok_eval b) _
    rw [tendsto_pi_nhds]
    intro k
    simp only [bill, mapped]
    exact ((H _).add (H _)).sub ((H _).add (H _))
  simp only [realize]
  change (∀ k, bill U X e (send (U.ranked C)) k = (0 : ℕ → ℝ) k) ↔ _
  rw [← funext_iff]
  exact ⟨fun r => r ▸ h, tendsto_nhds_unique h⟩

end Registrar

open Supply PIT Registrar

variable {M : Machine I} {D : Type} {n : ℕ} (v : Viewer M) (X : Board M D n)

def alarm (i : I) (a : Pkt (M.N i) Grade) :=
  debt (fun s => (v.lamp i).eval (M.wire i (a.mul ((X.obj s).box i))))
    (fun _ _ g => (v.lamp i).eye.map
      (M.fire i (((X.map g.le).val i (v.mask i)).wl a)))

public theorem flicker [AddCommGroup D]
    (U : UFrame I) (v : Viewer M) (X : Board M D n) :
    ∃ g : (i : I) → Pkt (M.N i) Grade → ℝ, ∀ p : Sheet M.N D,
      (∀ s, (U.ranked _).ok (v.obj (p * X.obj s).box)) →
        ((v.reader U).Exact (X.wl p) ↔ Tendsto (fun i => g i (p.box i)) U.f (𝓝 0)) := by
  let := TopologicalSpace.metrizableSpaceMetric (ℕ → ℝ)
  refine ⟨fun i a => dist (alarm v X i a) 0, ?_⟩
  intro p hp
  rw [← tendsto_iff_dist_tendsto_zero]
  let P := U.ranked fun i => (v.lamp i).H.C
  exact invoice U (fun s => P.seqObj _ (hp s))
    (fun _ _ g => P.seqMor _ _ (v.map ((X.wl p).map g.le)))
