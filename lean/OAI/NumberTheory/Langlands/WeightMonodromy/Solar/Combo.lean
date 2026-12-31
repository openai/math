module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade

/-!
# Local configuration for pad extraction

We package a local thermal head with the observations on two labels,
target and auxiliary (pad). The sum observation is fresh for some field
size. A pulse on it is *not* itself split. But the midpoint with a free
anchor on the pad label splits whenever the target observation at this
head is also fresh (possibly for a different field size).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open EN Thread

structure Combo (G : Geo finiteKit) (A B : Lab finiteKit) where
  K : Type
  [field : Field K]
  T : Thermal K
  input : Input T G
  y : T.Tag → A → K
  z : T.Tag → B → K
  sz (i w) (x) : (T.τ i w).abs (z (T.tag i w) x) ≤ 1
  joint : ∃ k, 2 ≤ k ∧ T.Slot (L := ↥(A.prod B)) k (fun i x => y i x.1 + z i x.2)

attribute [instance] Combo.field

variable {G : Geo finiteKit} {A B : Lab finiteKit}

namespace Combo

variable (c : Combo G A B)

def Hit (q : ℕ) : Prop := 2 ≤ q ∧ c.T.Slot q c.y

def mix (i : c.T.Tag) (x : A.prod B) : c.K :=
  c.y i x.1 + c.z i x.2

def pair (b : Blade) (t : ℝ) : State G (A.prod B) :=
  c.input.showPanel (c.T.sensorOne (A.prod B) 0 (t • b.pulse) c.mix)

def still (g : MT.Image) (t : ℝ) : State G A :=
  c.input.ray A 0 (t • g) c.y

structure Splits : Prop where
  linear {q : ℕ} (h : c.Hit q) (b : Blade) {t : ℝ} (ht : 0 ≤ t) :
    dist (c.pair b t) (0 ⊗ₑ anchor G B t) =
      t * dist (c.pair b 1) (0 ⊗ₑ anchor G B 1)
  midpoint {q : ℕ} (h : c.Hit q) (b : Blade) {t : ℝ} (ht : 0 ≤ t) :
    interp (c.pair b (2*t)) (0 ⊗ₑ anchor G B (2*t)) (1/2) =
      c.still (MT.shadow b.pulse) t ⊗ₑ anchor G B t

end Combo

class PadAPI : Prop where
  splits {G : Geo finiteKit} {A B : Lab finiteKit} (c : Combo G A B) : c.Splits

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
