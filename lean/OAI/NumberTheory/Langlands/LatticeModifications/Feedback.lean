module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.MeshSwitch

/-!
# The feedback law

Interface for the per-row calibration on the tier of trajectories
bounded at the coarse threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter EN Compression

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {Leg : Type} {c : ClockData Leg} {h : Chassis c} {m : Micro} {l : m.Leaf}

/-- Every trajectory is sane and admits a coarse bracket. -/
def Chassis.Songs.Clear (S : h.Songs p m l) : Prop :=
  ∀ r, (S r).Sane ∧ (S r).Bounded m.coarse

/-- Trajectories agree through row duration d. -/
def Chassis.Songs.Seen (S T : h.Songs p m l) (d : ℝ) : Prop :=
  ∀ r, (S r).See (T r) 1 d

namespace Vox
variable [Fintype Leg]

/-- All row beams have the designed trajectory calibration;
enough room for the independent pilot. -/
structure OnAir (D : Vox R p C) (h : Chassis c) (x : Chip) (m : Micro) : Prop where
  resonant : Resonant m
  ripe (l : m.Leaf) (r : h.Row m l) : Ripe m (h.msg D.tuner m l r)
  inTune (l : m.Leaf) (r : h.Row m l) (u : Traj p (h.Axis m l r)) :
    u.Sane → u.Bounded m.coarse → D.choir.InTune m (h.msg D.tuner m l r) u
  var {l : m.Leaf} (S : h.Songs p m l) (r) :
    (S r).Sane → (S r).Bounded m.coarse →
    ((D.vibe S).row r).variance ∈ Set.Icc (m.lg^4) (m.lg^12)
  caliber {l : m.Leaf} {S T : h.Songs p m l} :
    S.Clear → T.Clear → Mesh.Caliber x (D.vibe S) (D.vibe T)
  see {l : m.Leaf} {S T : h.Songs p m l} :
    S.Clear → T.Clear → ∀ {t}, 0 ≤ t →
    S.Seen T (x.leafAmp m l * m.M^2 * t) →
    dist (((D.vibe S).voltage x).point t) (((D.vibe T).voltage x).point t) ≤
      t / (4*m.peak^6)

lemma OnAir.taut {D : Vox R p C} {x : Chip}
    (ha : D.OnAir h x m) {S : h.Songs p m l} (hs : S.Clear) :
    (D.vibe S).Taut x :=
  (ha.caliber hs hs).taut

end Vox

/-- Feedback uniform in Vox and row trajectories. -/
def Fleet.Feedback (f : Fleet R p) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) (x : Chip),
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
        f.has D → D.OnAir h x m

class FeedbackKit : Prop where
  feedback [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
      (f : Fleet R p) : f.Rigorous → f.Feedback

end OAI.NumberTheory.Langlands.LatticeModifications
