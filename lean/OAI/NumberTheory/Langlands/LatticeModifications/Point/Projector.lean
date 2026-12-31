module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Shot.Brook

/-!
# Detector projectors

Select a reel/hire + grouping first. Then add net commands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

structure Projector (S : FieldSetup F) (D : Dress) (m : Micro) where
  R : Reel S.clock
  hire : Hire (D.take.stock Badge.chip m) R
  g : R.Groups

abbrev Projector.Lights (P : Projector S D m) (f : Face) :=
  P.g.Color → NetCmd S f P.R

abbrev Projector.shoot (P : Projector S D m) (N : P.Lights f) :
    Shot S f (D.take.stock Badge.chip m) :=
  ⟨P.R, P.hire, P.g, N⟩

variable [GenericKit.{0}]

namespace Antenna

variable (a : Antenna S B b f t)

abbrev ear (i : a.I) : Outpost B := a.o.out i

/-- All-ones offsets; the target pair is the center shifted by `g`. -/
def lamp {i} (c : a.Center i) (h : a.s.Wears D)
    (g : Offset S.n F) : a.s.sites D i :=
  ⟨fun j => (c ⟨j.val,by
    obtain ⟨j,hj⟩ := j
    rw [h.hull] at hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact a.has⟩).offset g, 1⟩

abbrev crowd (D : Dress) (i : a.I) (d : ℝ) :=
  a.s.r.spot D.hull a.s.blotter i d

open scoped Ac

variable [VelocityKit.{0}]

/-- One-request guard. -/
def Shields {i} (c : a.Center i) (r : Request S f (a.s.stock D i)) : Prop :=
  ∀ d > (0:ℝ), ∀ x ∈ a.crowd D i d,
    ∀ e : Optic (a.ear i) S _, r.Acts t c e →
      rk (Optic.image e (a.s.u*d) (a.s.music D i x)) ≤ (a.s.stock D i).toll d

theorem guards_of_shields {G : Show S f D}
    (h : ∀ᶠ i in a.s.U.f, ∀ c : a.Center i, a.On i c →
      ∀ r ∈ G (a.s.m D i), a.Shields c r) :
    a.Guards G := by
  intro lo hlo
  filter_upwards [h] with i hi
  intro c hc d hd x hx r hr
  exact hi c hc r hr d (hlo.trans_le hd) x hx

def Backed : Prop :=
  ∃ f : Fleet B.rates a.o.p, f.tuner = t ∧ f.Rigorous ∧ ∀ i, f.has (a.ear i).vox

def SoundWaves : Prop :=
  ∀ {D}, a.s.Wears D →
    ∀ n, ∀ᶠ i in a.s.U.f, ∀ x, a.s.r.Allows D.hull n i x →
      (a.s.stock D i).Taut (a.ear i).vox (a.s.music D i x) ∧
      ∀ {P : Projector S D (a.s.m D i)},
        P.hire.Testable (a.ear i).vox (a.s.m D i).coarse (a.s.music D i x)

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
