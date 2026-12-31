module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Force
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fade
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Start
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Drop
import OAI.NumberTheory.Langlands.MassBasic

/-!
# The gate propagation certificate
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable {d : ℕ} {X Y : Berth} {s : Sonar d Y.dial}
  {S : X.slot.Act ⥤ Y.slot.Act}
  {C : Cable d X.dial Y.dial} {P : Y.dial.C ⟶ Y.dial.C}
  {R : Stand Y.dial} {L : ℝ} {m : Meter}
  {F : X.slot.Coef ⥤ Y.slot.Act} {β : (X.slot.Γ C.t ⋙ F) ⟶ S}

private lemma bare (ld : C.Loaded P R L β)
    (z : ℍ) {D : ℝ} (h : L ≤ D) :
    Bare F (Y.tests z R) D := by
  refine ⟨fun a => (ld.mass a).trans (mul_le_mul_of_nonneg_right h (X.slot.Q.mass_nonneg _)), ?_⟩
  rintro τ g pt ⟨gate,_,tiny,rfl⟩ a
  refine (tiny.on pt (ld.carries a)).trans
    (mul_le_mul_of_nonneg_left ?_ pt)
  exact mul_le_mul_of_nonneg_right h (X.slot.Q.mass_nonneg _)

private lemma at_base
    {g : Gate X.dial} {k : ℝ}
    (cover : g.Covers C.α |(C.t:ℝ)| C.r k)
    (f : ℝ) (v : X.slot.Act) :
    C.debt f v ≤ k * g.fee (X.enter.obj v) :=
  cover I le_rfl
    (by simpa only [show I.re = 0 by rfl,abs_zero] using (abs_nonneg (C.t:ℝ))) _ _


variable [PricingAPI]

private lemma at_y [FadeAPI]
    (live : C.Live s m) (report : Y.Reporting s)
    (seat : C.Seat S P R L)
    (ld : C.Loaded P R L β)
    {g : Gate X.dial} {k : ℝ}
    (cover : g.Covers C.α |(C.t:ℝ)| C.r k)
    (f : ℝ) (v : X.slot.Act) :
    miss Y.slot.Q f ((Y.slot.Γ C.y).map (β.app v)) ≤ k * g.fee (X.enter.obj v) := by
  rw [report.hears.missed, ((ld.agree v).map (s.hear C.y).h).missed (W := s.C.triCat),
    report.truePrice.post seat.shows]
  exact live.cover_y cover _ _

theorem currentAPI [ForceAPI] [FadeAPI] : CurrentAPI := by
  constructor
  intro d m w wf t k pk
  obtain ⟨c, pc, force⟩ := ForceAPI.uniform d w t
  obtain ⟨K,k2,k3,kc,kk⟩ : ∃ K, (2:ℝ) ≤ K ∧ 3*c ≤ K ∧ c*k ≤ K ∧ k ≤ K := by
    have pc' := pc.le
    refine ⟨2 + 3*c + c*k + k, ?_⟩
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  refine ⟨K,k2,?_⟩
  intro X Y s S C P R L pl ct live cf tp report seat
  subst t
  constructor
  · intro T U α routed
    have eq (f v) : shortfall α f v = C.debt f v := routed f v
    apply live.passes tp report.truePrice wf cf seat pc.le kc k3 pl force
    · intro f v; rw [eq]; exact live.debt_nonneg ..
    · intro f v; rw [eq]; exact le_mul_of_one_le_left (live.debt_nonneg ..) pk

  · rintro F β ld R' z η _ ⟨g,fits,cover,tiny⟩
    refine ⟨bare ld _ (le_mul_of_one_le_left (by linarith) (by linarith)), _,
      ⟨g,fits,tiny,rfl⟩, ?_, ?_⟩
    · exact live.passes tp report.truePrice wf cf seat pc.le kc k3 pl force
        (fun _ _ => g.fee_nonneg _) (at_base cover)
    · exact fun f v => (at_y live report seat ld cover f v).trans
        (mul_le_mul_of_nonneg_right kk (g.fee_nonneg _))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
