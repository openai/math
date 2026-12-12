module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Arc


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Hour

open MarkedSystems Puiseux

variable [Digit] {V : Chapel} {I : Type} (a : Hour V I)
    {i : I}

def setting (j : V.J) (σ : qbar →+* ℂ) (z : ℂ) : Setting (V.f j).C.B :=
  (V.f j).C.arc (σ.comp a.b) ((a.u j).map σ) z

def start (j : V.J) (z : ℂ) : Setting (V.f j).C.B :=
  a.setting j qbar.val.toRingHom z

/-- Puiseux coordinates: pin a frame, in an identification by Puiseux
series evaluation with a complex fiber (at a sector; no
packet condition needed).
At any other sector and any conjugate use `Follows` to identify. -/
structure SectorChart (j : V.J) (n : ℕ) where
  z : ℂ
  frame : (V.f j).levels n →+* ℂ
  reports : (a.start j z).Reports (frame.comp (algebraMap _ _))

/-- Arbitrary mark at an arc point. -/
def perch (p : a.Choice i) (j : V.J) (s w : ℂ) : (V.f j).P.Y :=
  haveI : Nonempty (V.f j).P.Y :=
    let t := a.place p s
    ((V.f j).P.exists_over ((V.f j).P.aux_mem t)).nonempty
  Classical.epsilon (a.At p j s w)

lemma at_perch {p : a.Choice i} {j : V.J} {s w : ℂ} (h : ∃ y, a.At p j s w y) :
    a.At p j s w (a.perch p j s w) :=
  Classical.epsilon_spec h

namespace SectorChart

variable {a} {j : V.J} {n : ℕ} (b : a.SectorChart j n)

/-- Inverse monodromy: coordinate change matrix after a turn. -/
def Winds (g : (V.f j).group n) : Prop :=
  Follows (a.start j b.z) (a.start j (b.z + 1)) (RingHom.id ℂ) b.frame
    (((V.f j).levels n).push g b.frame)

def wind : (V.f j).group n :=
  Classical.epsilon b.Winds

/-- The specified frame in the sector, under the Puiseux identification. -/
def Arrives (p : a.Choice i) (z : ℂ) (x : (V.f j).levels n →+* ℂ) : Prop :=
  Follows (a.start j b.z) (a.setting j p.σ z) p.aut.toRingHom b.frame x

open scoped unitInterval

/-- Code: vector coordinate change from Puiseux to Betti.
Use the straight path in the s-disk, marking coordinates flat.
The push is tested at path start, at 0. -/
def Sends (p : a.Choice i) (s z : ℂ) (y : (V.f j).P.Y) (g : (V.f j).group n) : Prop :=
  ∃ f : C(unitInterval, (V.f j).P.Y), f 1 = y ∧
    (∀ t : unitInterval, a.At p j ((t:ℝ) • s) (q z) (f t)) ∧
    ∃ x, b.Arrives p z x ∧
      ((V.f j).levels n).push g x = (a.stop p).fr j n (f 0)

def code (p : a.Choice i) (s z : ℂ) (y : (V.f j).P.Y) : (V.f j).group n :=
  Classical.epsilon (b.Sends p s z y)

end SectorChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Hour
