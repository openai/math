module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
public import OAI.NumberTheory.Langlands.ScoreRealize

/-!
# Passive marker specifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Clip a score to the interval `[-r,r]`. -/
def trim (r : ℝ) (F : Score2 L) : Score2 L :=
  .constant (-r) ⊔ (F ⊓ .constant r)

/-- Centered with light tails (the clips should also stay centered).
The actual examples have centered Gaussian score laws. -/
structure Envelope (F : Score2 L) (a : ℝ) : Prop where
  mean : F.mean = 0
  bound : dist F 0 ≤ a
  mean_trim (r : ℝ) (hr : 0 ≤ r) : (trim r F).mean = 0
  tail (r : ℝ) (hr : 0 ≤ r) :
    dist F (trim r F) ≤ a * Real.exp (-((r / a)^2))

end

variable {S : Static} {G I : Type} {A : Alphabet}

/-- Two flags displayed on apart passive ports. -/
def ApartShown (F G : S.Flag A) : Prop :=
  ∃ (B C : Alphabet) (p : Port B A) (q : Port C A), p.Apart q ∧
    F ∈ Set.range (S.run p) ∧ G ∈ Set.range (S.run q)

/-- One flag and two "other" flags displayed from apart ports. -/
def ApartShown₂ (F G H : S.Flag A) : Prop :=
  ∃ (B C : Alphabet) (p : Port B A) (q : Port C A), p.Apart q ∧
    F ∈ Set.range (S.run p) ∧ G ∈ Set.range (S.run q) ∧ H ∈ Set.range (S.run q)

namespace Palette

variable (P : Palette S G I)

/-- On a matched edge the high signal y equals (up to ε)
the dry signal z after a gate. -/
def Matches (i : I) (g h : G) (ε : ℝ) : Prop :=
  dist (P.y i h) (S.run (P.hook i g h).port (S.run P.dryPort (P.z i))) ≤ ε

/-- Elsewhere, except at some bad edges: high signal can
be slightly nudged into a port apart from the low signal x. -/
def Misses (i : I) (g h : G) (ε : ℝ) : Prop :=
  ∃ F, dist (P.y i h) F ≤ ε ∧ (P.y i h).law = F.law ∧
    ApartShown (S := S) (S.run P.corePort (P.x g)) F

/-- Invariance test used with a copy of the cooling register. -/
def Latched (X : Screen S) (C : X.Flag P.core) (t : ℝ) : Prop :=
  let D := X.adjoin C (P.cold.scale t)
  X.run P.latch.port D = D

/-- Compatibility rule. Once latched, a flag can be combined with
the keep tags at a particular label `g`, and it then admits every hook
for `g`. A bare flag (on a unit register, e.g. an age ramp) can be included. -/
def Compatible : Prop :=
  ∀ (X : Screen S) (C : X.Flag P.core) (t : ℝ), P.Latched X C t →
    ∀ (r : X.Flag finiteKit.unit) (p : Port finiteKit.unit P.core) (i : I) (g h : G),
    let K := (X.play ((P.k g).scale t) + X.run p r) + X.play (P.k'.scale t)
    let F := X.run P.corePort (C + K)
    X.run (P.hook i g h).port F = F

variable [Fintype I]

/-- The dry signals after trimming, superimposed (sum in a common grid),
approximately oppose x for every label. -/
def Inverts (r e : ℝ) : Prop :=
  ∃ (E : Grid (I → ℝ) (S.Cut P.dry)) (W : S.Flag P.dry),
    let val (i : I) (ω : I → ℝ) := max (-r) (min (ω i) r)
    (∀ i, E.Realizes (trim r (P.z i)) (val i)) ∧
    E.Realizes W (fun ω => ∑ i, val i ω) ∧ W.mean = 0 ∧
    ∀ g, dist (S.run P.corePort (P.x g) + S.run P.dryPort W) 0 ≤ e

/-- Label-independent laws; occurrences of Matches and Misses will be
specified separately with the interactions. -/
structure Sound (B δ : ℝ) : Prop where
  env_x (g) : Envelope (P.x g) 10
  unit_x (g) : dist (P.x g) 0 = 1
  x_law (g h) : (P.x g).law = (P.x h).law
  env_k (g) : Envelope (P.k g) B
  env_k' : Envelope P.k' B
  env_cold : Envelope P.cold B
  opp : P.cold + P.heat = 0
  cold_x (g) : (P.x g).pair P.cold = 1
  env_y (i h) : Envelope (P.y i h) (10 / √(Fintype.card I))
  y_law (i h) : (P.y i h).law = (P.z i).law
  k_law (g h) : (P.k g).law = (P.k h).law
  latch_x (g) : P.Latched S.screen (P.x g) 1
  latch_zero : P.Latched S.screen 0 1
  x_k (g) : ApartShown₂ (S := S) (P.x g) (P.k g) P.k'
  y_k (i h g) : ApartShown₂ (S := S) (P.y i h)
    (S.run P.corePort (P.k g)) (S.run P.corePort P.k')
  compatible : P.Compatible
  inverts (r : ℝ) (hr : 0 ≤ r) :
    P.Inverts r (δ + 10 * Real.exp (-((r * √(Fintype.card I) / 10)^2)))

end Palette
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
