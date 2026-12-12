module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Pairs

/-!
# The local midpoint, and manipulating midpoint data

Recipe for *p-adic Schanuel* §8 and *Arithmetic estimates* §13.
The bare two-endpoint construction.
Active register X. Auxiliary B.
Wire cables on their product.
And spectator midpoint target on B.

* Flag node: four-line pair.
* O node: dimension one for auxiliary.
* Products: product auxiliary.
* No fillers here.

Related especially `HasSeedFactorization` (common input), `Convoy` (spectator,
per-endpoint recipe, explicit coordinates, combining layouts,
and choosing additive structure);
adapting similar definitions. Also FlagTests, including hale, Quartets.
Same credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds FlagTests Equiv Filter

local infixr:35 " ◇ₛ " => Reg.prod

variable {ι : Type} {X Y : Reg ι}

structure LocalMidpoint (X : Reg ι) where
  B : Reg ι
  bite : PairedExpression X B

def LocalMidpoint.tensor (h : LocalMidpoint X) (k : LocalMidpoint Y) : LocalMidpoint (X ◇ₛ Y) := ⟨_, h.bite.tensor k.bite⟩

def LocalMidpoint.rename (e : ∀ i, X i ≃ Y i) (h : LocalMidpoint X) : LocalMidpoint Y := ⟨_, h.bite.rename e⟩

def tiny (ι : Type) : Reg ι := { idx := fun _ => Unit }

@[implicit_reducible] def LocalMidpoint.cold (X : Reg ι) : LocalMidpoint X where
  B := tiny ι
  bite := {
    cable := fun _ => .O _
    spectator := fun C => hallO C _ }

/-- Like Convoy.codeAdd for general radix. -/
abbrev codeAdd (L : ℕ) (X : Type) [Fintype X] [Nonempty X] : AddCommGroup X := by
  classical
  exact if h : Nonempty (Σ m, X ≃ (Fin m → ZMod L))
        then h.some.2.addCommGroup
        else someAdd X

/-! ## Local hot construction -/

def mateB (s t : ℝ) := s + 3*(t-s)
def mateT (s t : ℝ) := t + (t-s)

/-- Temperature on translated quartet template, at parameter j.
For s ≤ t it's s + j(t−s). -/
def level (s t j : ℝ) := min s (mateB s t) + j * |t-s|

variable (X)
variable (a : ∀ i, AddCommGroup (X i)) (s t : ι → ℝ)

def low (i : ι) := level (s i) (t i) 0

def high (v : Bool) (i : ι) := level (s i) (t i) (cond v 2 4)

def warm (v : Bool) : Cable (X ◇ₛ X) :=
  (Cable.wire X (low s t)).tensor (.wire X (high s t v))

/-- Send (x,z) to (x,z−x). Thus reads x,x+y. -/
def unplus {R : Type} (g : AddCommGroup R) : Perm (R × R) :=
  (prodCongr (Equiv.neg _) (Equiv.neg _)).trans <|
    (skew g).trans (prodCongr (Equiv.neg _) (Equiv.refl _))

def bend (v : Bool) (i : ι) : Perm (X i × X i) :=
  cond v (unplus (a i)) (.refl _)

/-- Put whichever coordinate we need first. -/
def flipPair (i : ι) : Perm (X i × X i) :=
  if s i ≤ t i then .refl _ else prodComm ..

@[implicit_reducible] def LocalMidpoint.hot : LocalMidpoint X where
  B := X
  bite := {
    cable := fun v => ((warm X s t v).perm (Y := X ◇ₛ X) (bend X a v)).perm (flipPair X s t)
    spectator := fun C =>
      let S := limUnder C.U s
      let T := limUnder C.U t
      C.flag (X.safe C.mood) a (mateB S T) (mateT S T) }

variable {X} {G : Reg ι → Type}

/-- Recipe for stock (ignores non-stock constructors). -/
def wafer (L : ℕ) : {X : Reg ι} → Seed G X → LocalMidpoint X
  | _, .O X => LocalMidpoint.cold X
  | _, .flag X a s t => LocalMidpoint.hot X a s t
  | _, .ghz X s t => LocalMidpoint.hot X (fun _ => codeAdd L _) s (fun i => max (s i) (t i))
  | _, .tensor x y => (wafer L x).tensor (wafer L y)
  | _, .perm e x => (wafer L x).rename e
  | X, .gate .. => LocalMidpoint.cold X
  | X, .seg .. => LocalMidpoint.cold X

lemma unplus_apply {R : Type} (g : AddCommGroup R) (x z : R) :
    unplus g (x,z) = (x,z-x) := by simp [unplus, skew]; abel

variable [OperatorBounds]

section

variable (X)

/-- Readout of the four-line endpoint. -/
def portion (C : PriceSystem ι) (v : Bool) : Hall C ((X ◇ₛ X).safe C.mood) :=
  run (AdmissibleGate.perm (bend X a v)) ((warm X s t v).eval C)

abbrev flipG {C : PriceSystem ι} :
    (X.safe C.mood ◇ X.safe C.mood) ⇝ (X.safe C.mood ◇ X.safe C.mood) :=
  AdmissibleGate.perm (flipPair X s t)

end

open Topology

/-- Local four-line data including which template we keep. -/
structure Pieces (C : PriceSystem ι) : Prop where
  local_pair (X : Reg ι) (a : ∀ i, AddCommGroup (X i)) {s t : ι → ℝ} {S T : ℝ}
      (hs : Tendsto s C.U (𝓝 S)) (ht : Tendsto t C.U (𝓝 T))
      (L : FlagTemplateLaws C) (W : (X.safe C.mood).Warm) :
      let l := level S T
      let q := fun j => C.ghz (X.safe C.mood) (l j) (l j)
      let x := C.flag (X.safe C.mood) a
      let y := chord (portion X a s t C false) (portion X a s t C true) halfTime
      let z v := (warm X s t v).eval C
      y = x (l 0) (l 1) ⊠ x (l 3) (l 2) ∧
      run (flipG X s t) y = x S T ⊠ x (mateB S T) (mateT S T) ∧
      (∀ v, z v = q 0 ⊠ q (cond v 2 4))

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
