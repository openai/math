module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festive
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.PaymentCollect
public import OAI.NumberTheory.Langlands.BUP.SlideAe
import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sign
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints

/-!
# Curtains

Bookkeep the calibrated direction space of a festive performance.
We move it contravariantly along DG arrows; ask preservation by
ordinary (not normalized) pullback.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
open _root_.CategoryTheory DG Calibration

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {ι κ μ : Type} {L : Lab ι} {M : Lab κ} {H : Lab μ}
    (V : L.Venue) (W : M.Venue)

def curtain (e : Performance V.C N) : Submodule ℂ (V.C.Obj → ℂ) where
  carrier := {q | ∀ z ∈ L.tube, Admits e.action (V.P.price z) q}
  zero_mem' _ _ := ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  add_mem' h g z hz := ⟨Submodule.add_mem _ (h z hz).1 (g z hz).1,
    Submodule.add_mem _ (h z hz).2 (g z hz).2⟩
  smul_mem' c q h z hz := by
    simp only [Admits,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
    exact ⟨
      Submodule.sub_mem _ (Submodule.smul_mem _ c.re (h z hz).1)
        (Submodule.smul_mem _ c.im (h z hz).2),
      Submodule.add_mem _ (Submodule.smul_mem _ c.re (h z hz).2)
        (Submodule.smul_mem _ c.im (h z hz).1)⟩

/-- Map curtains back. -/
def DrawCurtain (e : Performance V.C N) (p : Performance W.C N) (F : V.C ⟶ W.C) :=
  ∀ q ∈ W.curtain p, q ∘ F.obj ∈ V.curtain e

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory DG Calibration Lab

/-- Transfer for calibrated venues, for one coefficient category. -/
class CurtainLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  /-- Isomorphism invariance. -/
  invariant {ι : Type} {L : Lab ι} {V : L.Venue} {e : Performance V.C N} {q} :
    q ∈ V.curtain e → ∀ {x y}, (x ≅ y) → q x = q y
  /-- Closed for limits with uniform funding. -/
  closed {ι : Type} {L : Lab ι} {V : L.Venue} {e : Performance V.C N} :
    V.Staffed → V.Festive e → ∀ z ∈ L.tube, ∀ k,
      IsClosed {q | q ∈ V.curtain e ∧ V.Funds z k q}
  /-- All Euler coefficients. -/
  writer {ι : Type} {L : Lab ι} {V : L.Venue} {e : Performance V.C N} :
    V.Staffed → V.Festive e → ∀ d : Venue.Writer ι, (fun X => d (V.P.χ X)) ∈ V.curtain e
  /-- Any interior pair of points. -/
  draws {ι κ : Type} {L : Lab ι} {M : Lab κ} {V : L.Venue} {W : M.Venue}
    {e : Performance V.C N} {t : Performance W.C N} {F : V.C ⟶ W.C}
    {z w r} :
    V.Staffed → V.Festive e →
    e.action.DSlide t.action F → z ∈ L.tube → w ∈ M.tube →
    F.Shows (V.P.price z) (W.P.price w) r → V.DrawCurtain W e t F
  /-- Reading a ticket. -/
  ticket {ι κ : Type} [Finite ι] {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m : Seal.Mode} {W : M.Venue} {r : A.seed.Carriage N}
    {e : Performance (A.sec m).C N} {t : Performance W.C N}
    {p : Route ι κ} {g : A.seed.Rep W.C.Obj} {q y} :
    A.Carnival m r e → W.License L p → W.Festive t → r.Rides g.trace t.action →
    A.Tender m W p g q y → W.Through (p L.base) q → q ∈ W.curtain t →
    y ∈ (A.sec m).curtain e

end OAI.NumberTheory.Langlands.LatticeModifications
