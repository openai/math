module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Bounded charges on Books

Book of possibly collapsed fare record at a face. Charges bounded uniformly
at the face therefore limit to a charge on the book.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

open CategoryTheory Filter Topology

variable {ι : Type} {L : Lab ι}

private theorem fare_eq {T : TriCat} (C : L.Chart T) (z : ι → ℂ) {X Y} (e : X ≅ Y) :
    C.fare z X = C.fare z Y := by
  have h : (fun w => (C.price w).fare X) = (fun w => (C.price w).fare Y) := by
    funext w
    unfold Price.fare
    rw [(C.price w).mass_iso e, (C.price w).Z_iso e]
    refine congrArg _ (funext fun t => ?_)
    unfold Price.r
    rw [(C.price w).Z_iso ((C.price w).piece_iso _ _ e).some]
  rw [Chart.fare, h]; rfl

private theorem cm : Continuous Fare.m := continuous_fst

namespace Catalog

variable {I : Type} {U : UFrame I} (B : Catalog U L)

/-- Uniform charge bound, allowing for componentwise scales in the catalog. -/
def Paid (z : ι → ℂ) (k : ℝ) (q : ∀ i, (B.C i).Obj → ℂ) : Prop :=
  ∀ᶠ i in U.f, ∀ X, ‖q i X‖ ≤ k * (B.bid z i X).m

/-- Compatibility to the extent of descending component charges. -/
structure Cash (q : ∀ i, (B.C i).Obj → ℂ) : Prop where
  isCharge : ∀ᶠ i in U.f, IsCharge (C := (B.C i).triCat) (q i)
  paid : ∃ k, B.Paid L.base k q

variable {B} {q : ∀ i, (B.C i).Obj → ℂ} {P : Press B.C} {d : ℕ}

private theorem cbase (L : Lab ι) : L.base ∈ L.ctube :=
  subset_closure (s := {x | L.Pos x}) L.base_mem

private theorem conv {f : I → ℂ} {g : I → ℝ} {r}
    (h : ∀ᶠ i in U.f, ‖f i‖ ≤ g i) (t : Tendsto g U.f (𝓝 r)) :
    ∃ a, Tendsto f U.f (𝓝 a) := by
  obtain ⟨a, _, ha⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_closedBall 0 (r+1)) (U.ultra.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in U.f, f i ∈ Metric.closedBall 0 (r+1) from by
      filter_upwards [h, t.eventually (ge_mem_nhds (lt_add_one r))] with i hi yi
      exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hi.trans yi)))
  exact ⟨a, ha⟩

namespace Cash

variable [BookLaw] (h : B.Cash q) (p : B.InPrint d P)
include h p

theorem summable : (B.K P).Summable q := by
  obtain ⟨k, hk⟩ := h.paid
  have b (X : (B.K P).pre.Obj) : ∀ᶠ i in U.f,
      ‖q i (X.1 i)‖ ≤ k * (B.bid L.base i (X.1 i)).m :=
    hk.mono fun _ a => a _
  refine ⟨h.isCharge, fun X => ?_, fun X hx => squeeze_zero_norm' (b X) ?_⟩
  · exact conv (b X) ((cm.continuousAt.tendsto.comp (p.fare (cbase L) X)).const_mul k)
  · have a : Tendsto (fun i => (B.bid L.base i (X.1 i)).m) U.f (𝓝 0) :=
      (p.accepts.neg _ X.2).mp hx
    simpa only [mul_zero] using a.const_mul k

theorem take_isCharge :
    IsCharge (C := (B.print P).C.triCat) ((B.K P).take q) :=
  (h.summable p).isCharge p.valid

theorem take_funds {z} (hz : z ∈ L.ctube) {k} (b : B.Paid z k q) :
    (B.print P).Funds z k ((B.K P).take q) := by
  intro X
  obtain ⟨x, ⟨e⟩⟩ := p.valid.exists_rep X
  rw [← fare_eq _ _ e, ← (h.take_isCharge p).iso e]
  exact le_of_tendsto_of_tendsto (((h.summable p).tendsto p.valid x).norm)
    ((cm.continuousAt.tendsto.comp (p.fare hz x)).const_mul k)
    (b.mono fun _ a => a _)

theorem take_through : (B.print P).Through L.base ((B.K P).take q) := by
  obtain ⟨k, b⟩ := h.paid
  exact ⟨h.take_isCharge p, k, h.take_funds p (cbase L) b⟩

end Cash

end Catalog
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
