module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vibe
public import OAI.NumberTheory.Langlands.LatticeModifications.Messages
public import OAI.NumberTheory.Langlands.LatticeModifications.Played
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs

import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Playing the shell as a coherent family

* `Choir`: all physical rates at a single local evaluation.
* `sing`: straightened shell trajectory, any message.
* `hum`: spectator thermals.
* `vibe`: leaf instruments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open EN Real Lab

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}

namespace RateAtlas.Family
variable {A B : Lab finiteKit}

def tens (x : R.Family G A) (y : R.Family G B) : R.Family G (A.prod B) where
  atRate w := x w ⊗ₑ y w
  coherence h := by rw [R.joinState_tens,x.coherence,y.coherence]

def beamTens (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.RayBeam (R.Family G A)) (y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.RayBeam (R.Family G B)) :
    _root_.OAI.NumberTheory.Langlands.LatticeModifications.RayBeam (R.Family G (A.prod B)) where
  point t := tens (x.point t) (y.point t)
  variance := x.variance + y.variance
  start := by rw [x.start,y.start]; ext; simp [tens]
  ray {s t} hs ht := by
    change dist (x.point s 1 ⊗ₑ y.point s 1) (x.point t 1 ⊗ₑ y.point t 1) ^ 2 = _
    rw [dist_tens_sq,mul_add]
    exact congrArg₂ (· + ·) (x.ray hs ht) (y.ray hs ht)

/-- Path at all rates. -/
abbrev Path (R : RateAtlas K) (G : Geo K) (A : Lab finiteKit) :=
  ℝ → (w : PosReal) → State (G.pull (R w)) A

def gather (f : Path R G A) : ℝ → R.Family G A :=
  fun t => Classical.epsilon fun x => ∀ w, x w = f t w

def Coherent (f : Path R G A) : Prop :=
  ∀ {t}, 0 ≤ t → ∀ {a b w : PosReal} (h : a + b = w), R.joinState h (f t a) (f t b) = f t w

lemma gather_apply {f : Path R G A} (h : Coherent f) {t : ℝ} (ht : 0 ≤ t) :
    ∀ w, gather f t w = f t w := by
  exact Classical.epsilon_spec (p := fun x : R.Family G A => ∀ w, x w = f t w)
    ⟨⟨f t,h ht⟩,fun _ => rfl⟩

/-- Exact ray if possible. -/
def assemble (f : Path R G A) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.RayBeam (R.Family G A) :=
  Classical.epsilon fun b => ∀ {t}, 0 ≤ t → ∀ w, b.point t w = f t w

lemma assemble_apply {f : Path R G A} (h : Coherent f)
    (h0 : f 0 1 = 0) (V : ℝ)
    (hr : ∀ {s t}, 0 ≤ s → 0 ≤ t → dist (f s 1) (f t 1) ^ 2 = (s-t)^2 * V) :
    ∀ {t}, 0 ≤ t → ∀ w, (assemble f).point t w = f t w := by
  unfold assemble
  refine Classical.epsilon_spec
    (p := fun x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.RayBeam (R.Family G A) => ∀ {t}, 0 ≤ t → ∀ w, x.point t w = f t w)
    ⟨⟨gather f,V,?_,fun {s t} hs ht => ?_⟩,
    fun ht => gather_apply h ht⟩
  · exact Family.eq _ _ ((gather_apply h le_rfl _).trans h0)
  · change dist (gather f s 1) (gather f t 1) ^ 2 = _
    rw [gather_apply h hs,gather_apply h ht]
    exact hr hs ht

end RateAtlas.Family

namespace LatticeModifications
open RateAtlas.Family Compression ArithmeticIntersections.Meters

structure Choir (R : RateAtlas K) (G : Geo K) (p : Nat.Primes) where
  model (w : PosReal) : PhysicalModel p (G.pull (R w))

namespace Choir
variable {p : Nat.Primes} (Q : Choir R G p)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Lab finiteKit}

def song (z : Msg ι Unit A) (T : Traj p ι) : RateAtlas.Family.Path R G A :=
  fun t w => played (Q.model w) z T.Λ T.M (max 0 t)

def sing (m : Micro) (z : Msg ι Unit A) (T : Traj p ι) : RayBeam (R.Family G A) :=
  RayBeam.straighten (gather (Q.song z T)) √(z.disp (G.pull (R 1)) 1 + T.mean) m.soot

end Choir

namespace Micro

variable (m : Micro) (ι : Type) [Fintype ι]

def thermals : RateAtlas.Family.Path R G (m.spareLab ι) :=
  fun t w => tensPi (Parts.fpi _) fun s => (m.box ι s).thermal (G.pull (R w)) t

def hum : RayBeam (R.Family G (m.spareLab ι)) :=
  assemble (m.thermals ι)

end Micro

namespace Chassis
variable {Leg : Type} {c : ClockData Leg} (h : Chassis c)

/-- Input for one leaf. -/
abbrev Songs (p : Nat.Primes) (m : Micro) (l : m.Leaf) :=
  ∀ r : h.Row m l, Traj p (h.Axis m l r)

end Chassis

namespace Choir

variable {p : Nat.Primes} (Q : Choir R G p)
variable {Leg : Type} {c : ClockData Leg} {h : Chassis c}
variable {m : Micro} {l : m.Leaf}

def vibe (t : Tuner) (S : h.Songs p m l) : Vibe R G h m l where
  row r := beamTens (Q.sing m (h.msg t m l r) (S r)) (m.hum _)

end Choir

end LatticeModifications

end OAI.NumberTheory.Langlands
