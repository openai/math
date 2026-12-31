module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
public import OAI.NumberTheory.Langlands.BandDef
public import OAI.NumberTheory.Langlands.Price.JPActs.Layers
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary.CloudBill
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PhaseCore

/-!
# JP readiness of thread performers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel

open DG ArithmeticShtukas.Mountain Scalary

variable {I : Type} {U : UFrame I}
variable {ι : Type} {L : Lab ι} {V : L.Venue} {B : I → Bench}
    {S : Performance V.C (Bench.thread U B)}

lemma jpActs (h : V.Revel Bench.Thread.wt S) {P : Price V.C.triCat}
    {p : V.C.triCat → ℝ} {k : ℝ} (cap : P.Capped p k) (a : Bench.thread U B) :
    P.JPActs p (S.actor a).h (Bench.Thread.wt a) := by
  obtain ⟨m,q⟩ := h.wave
  let w := Bench.weight U B
  have f : ∀ r, 0 < r → ∃ a, w.mass a = r :=
    fun _ hr => Bench.Thread.width U B _ hr.le
  refine ⟨inferInstance, (S.actor a).exact, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hv => actor_high S w.nonneg w.add w.one f (@q) P hv a
  · intro b v hv
    apply P.low_iff_r.mpr
    intro t g
    change P.r t ((S.actor a).ob v) = _
    rw [actor_r S w.nonneg w.add w.one f (@q), P.low_iff_r.mp hv t g, mul_zero]
  · intro v
    rw [←Complex.real_smul]
    exact actor_cost S w.nonneg w.add w.one f (@q) P (M := 1) (fun _ _ _ e => P.add e)
      (fun x => by simpa only [one_mul] using P.norm_Z_le_mass x) a v
  · exact actor_fee S w.nonneg w.add w.one f (@q) P cap.charge cap.bound a
  · exact actor_mass S w.nonneg w.add w.one f (@q) P a

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
