module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Amici
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Saddle
import OAI.NumberTheory.Langlands.Probe.CurryAPI
import OAI.NumberTheory.Langlands.Probe.Reindex

/-!
# Bare horizontal price at the yaw-zero paid tester

Run a daylight wheel stamped on the left at positive widths;
use both its first axis and an enlarged family of axes. Dawn
makes both observations cross into the paid tester, with the required
agreement on all positive-width corners.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open DG Probe _root_.CategoryTheory

theorem spoke {σ : Type} (d : Option σ → ℕ) :
    ∃ (f : Line ℚ (tip d) ⥤ Line ℚ d), ∃ (_ : f.Additive), Spoke f := by
  let e := fun i => d (some i)
  let ix : Option σ ≃ Unit ⊕ σ :=
    { toFun := fun i => i.elim (.inl ()) Sum.inr
      invFun := Sum.elim (fun _ => none) some
      left_inv := fun i => by cases i <;> rfl
      right_inv := fun i => by cases i <;> rfl }
  let r : Relabel (Sum.elim (tip d) e) d :=
    ⟨ix,fun i => by cases i <;> rfl⟩
  refine ⟨AxisSum.lineL (tip d) e 0 ⋙ r.line, inferInstance, ?_, ?_⟩
  · intro t
    change bundle d (Sum.elim t.level 0 ∘ ix) = _
    congr 1
    funext i
    cases i <;> rfl
  · rintro x ⟨⟩ h hh
    rw [cpx.map_comp, Strict.comp_obj, AxisSum.map_ksL]
    exact ⟨_, none, r.map_ks _ none _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Rees Teller Wall Emission

set_option autoImplicit false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {r : Roster} {S : Wall.Shape r}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
  {p : x.Wide} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {j : ℕ → ℕ} {H : F → ℚ}

open DG _root_.CategoryTheory Lab
variable [Serre.Available.{0}] {w : Kiosk (x.machine m)}

open Shuttle

theorem sunReady [DayLaw] [TicketLaw] [MintLaw] [Probe.PricingAPI] [Test.RFLaw]
    [CanvasLaw] [CastLaw] [DepositLaw] [LoginLaw] [Forge.DialLaw]
    (h : D.Fits b j) (fin : w.left.Final (m.station U F)) (ph : ∀ i, 0 < H i) :
    SunReady (pod D H) (seat x U F m w) (D.office.reader U) (x.chime U F m H) := by
  have s := gust_ok ph h.one
  obtain ⟨u,p⟩ := h.wheel s (fun _ => rfl)
  have v := h.saddle_final s (fun _ => rfl) p fin
  have dbl := slider_double (w := w) h v.bare v.along v.slider
  obtain ⟨f,a,b⟩ := spoke (Forge.dims (fun i => x.axis _ _ m (gust H i)))
  have eq (t) : ((u.ruler fun i => (gust H i).path).tag t : Entry I Q.Yaw) =
      0 + ∑ i, (gust H i).path (t.level i) := by
    unfold Forge.Wheel.ruler Atlas.tag
    exact congrArg (0 + ·) (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))
  refine of_fan h ph b dbl rfl ?_ v.paid.calibrated (fun t => ?_) (fun t => ?_)
  · change F.pack (1 • gust H none) = H
    rw [one_smul,gust_pack]
  · rw [eq]
    exact (gust_tag (I := I) (D := Q.Yaw) H t.level).2
  · rw [eq]
    exact (gust_tag (I := I) (D := Q.Yaw) H t.level).1

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
