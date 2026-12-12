module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseTests

/-!
# From Fourier inversion through a joint to classical translation

Extra pins for *Arithmetic estimates* F and the quinary variant in *p-adic Schanuel*.
Credits as in Lever and CuspComparison.Tests.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL CAT Filter Topology
open scoped Alphabet unitInterval

namespace Trolley
open CuspComparison Arena

def root (N : ℕ) := Complex.exp (2 * Real.pi * Complex.I / N)

def freq (k : ℝ) (m : ℤ) := 2 * Real.pi * Complex.I * m / k

def half (N : ℕ) := Set.Icc (-((N:ℤ)-1) / 2) (((N:ℤ)-1) / 2)

def side (N : ℕ) (b : Bool) : Set ℤ :=
  if b then {m | -(N:ℤ) ≤ 2*m ∧ 2*m < N} else {m | -(N:ℤ) < 2*m ∧ 2*m ≤ N}

structure Fits (N : ℕ) {Q : Type} (m : Q → ℤ) : Prop where
  sym (w : ℂ) : EvenList (fun q => w * m q)
  test (k : ℝ) (hk : 0 < k) :
    EvenList (freq k ∘ m) ∧ ∀ q, ‖freq k (m q)‖ ≤ Real.pi * N / k

structure Lists : Prop where
  single (h : ℕ) :
    let N := 5 ^ h
    ∃ m : ZMod N → ℤ, Fits N m ∧ ∀ q, m q ∈ half N ∧ ↑(m q) = q
  double (N : ℕ) [NeZero N] :
    ∃ m : ZMod N × Bool → ℤ, Fits N m ∧
      (∀ qb, (m qb : ZMod N) = qb.1) ∧
      ∀ b, Set.range (fun q => m (q,b)) = side N b

def fraction {N : ℕ} (j : ZMod N) : ℂ := j.val / (N : ℂ)

structure Notes : Prop where
  atRoot {N : ℕ} [NeZero N] (j q : ZMod N) {m : ℤ}
    (r : (m : ZMod N) = q) {k : ℝ} (hk : 0 < k) :
    Complex.exp (k * (fraction j * freq k m)) = root N ^ ((j.val : ℤ) * m) ∧
    root N ^ ((j.val : ℤ) * m) = Complex.exp (k * cycl k id j q)
  atLog {N : ℕ} [NeZero N] (j : ZMod N) (m : ℤ) {q : ℂ} (hq : q ≠ 0)
    {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    Complex.exp (k * ((t * fraction j) * (N * m * Complex.log q / (k * t)))) =
      q ^ ((j.val : ℤ) * m)

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]

variable (j : X → Q)
abbrev addBy (j : X → Q) := fun x => Equiv.subRight (-j x)

abbrev dry :=
  F.oldZip X Q ⨟ F.oldMap (shear (-j)) ⨟ invG (F.oldZip X Q)

abbrev wet := F.oldTileKey X Q (addBy j)

-- Lift, then shift also the ghost (as in Lever).
abbrev lift :=
  (invG assocG ⨟ dry F j ⨷ idG (A := F.fresh Q)) ⨟ assocG

abbrev switched : F.old X ◇ F.old Q ◇ F.fresh Q ⇝
    (F.old X ◇ F.fresh Q) ◇ F.old Q :=
  idG ⨷ swapG ⨟ invG assocG

abbrev both :=
  lift F j ⨟ ((switched F ⨟ wet F j ⨷ idG) ⨟ invG (switched F))

variable (Q)
abbrev low (u t : ℝ) := F.beam Q t ⊠ frost F Q u

abbrev cross := F.oldTileKey Q Q Equiv.addLeft

abbrev high (u t : ℝ) := run (cross F Q) (F.beam Q u ⊠ F.tile Q u t)

def arc (u t : ℝ) := if t ≤ u then low F Q u t else high F Q u t

variable {Q}
def wetCost (a : F.A X) (u : ℝ) :=
  dist (run (wet F j) (seat F a Q u)) (seat F a Q u)

def fare (a : F.A X) (u t : ℝ) :=
  let s := F.R.embed a ⊠ arc F Q u t
  dist (run (both F j) s) s

structure Trip (a : F.A X) (u : ℝ) : Prop where
  joint : high F Q u u = low F Q u u
  geodesic (s t) : dist (arc F Q u s) (arc F Q u t) ^ 2 = (t-s)^2 * width Q
  leaves :
    idG ⨷ cross F Q ⨟ both F j =
      lift F j ⨟ idG ⨷ cross F Q
  driveGate [Fintype Q] [DecidableEq Q] :
    (lens F 0 X Q).act (drive F 0 fun x => perm (addBy j x)) = run (wet F j)
  start {l : ℝ} (h : l ≤ u) (ha : Lower l a) :
    run (dry F j) (F.R.embed a ⊠ F.beam Q l) = F.R.embed a ⊠ F.beam Q l ∧
    fare F j a u l = wetCost F j a u
  decreases : Antitone (fare F j a u)
  tail {t} (h : u ≤ t) :
    fare F j a u t = displacement (-j) a (F.A.anchor Q u)
  cheaper {l : ℝ} (h : l ≤ u) (ha : Lower l a) :
    displacement (-j) a (F.A.anchor Q u) ≤ wetCost F j a u

abbrev struck {N : ℕ} [NeZero N] (j : X → ZMod N) (x : X) :=
  ComplexGL.wave fun q => F.k * cycl F.k j x q

structure HodgeSystem : Prop where
  trip {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]
    (j : X → Q) (a : F.A X) (u : ℝ) :
    Trip F j a u
  fixes {X Q : Type} [Alphabet X] [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (U : ComplexGL Q) (h : Uni U) (a : F.A X) (u : ℝ) :
    (lens F 0 X Q).act (drive F 0 fun _ => U) (seat F a Q u) = seat F a Q u
  basis (N : ℕ) [NeZero N] :
    ∃ U : ComplexGL (ZMod N), Uni U ∧
      (∀ i q, U.val i q = ((root N ^ q.val) ^ i.val)⁻¹ / Real.sqrt N) ∧
      ∀ (X : Type) (j : X → ZMod N) x,
        U * struck F j x = perm (addBy j x) * U
  fareOne {X : Type} [Alphabet X] {N : ℕ} [NeZero N] [Alphabet (ZMod N)]
    (j : X → ZMod N) (a : F.A X) (u : ℝ) :
    wetCost F j a u = (glass F).fee u a (cycl F.k j)
  fareJoint {X : Type} [Alphabet X] {N : ℕ} [NeZero N] [Alphabet (ZMod N)]
    {κ : Type} [Fintype κ] (j : X → κ → ZMod N) (a : F.A X) (u : ℝ) :
    wetCost F j a u ≤ ∑ b, (glass F).fee u a (cycl F.k (fun x => j x b))

end

open scoped NNReal

section
variable [Digit] {ι κ : Type} (B : DigitBand ι) (lead : κ ↪ ι) (d : ℕ)

abbrev fine (x : Labels B) :=
  ((B.cut (CuspComparison.slot B lead d).lo).split x).1

def exactDigit (j : Labels B → κ → DigitRing d) : Prop :=
  ∃ h : CuspComparison.slot B lead d ≤ B, ∀ x b,
    let w := ((B.cut (CuspComparison.slot B lead d).lo).split x).2
    (j x b).val = (((DigitBand.finish h).split w).1 (lead b)).val

end

def TranslationEstimates [OriginalSpaceLaws] [Digit] {α : Type} (U : Filter α)
    (F : α → ThermalInput) [∀ i, (F i).Policy] [∀ i, Fact (PeriodBounds.FlagTests.FlagTemplateLaws (F i).C)] : Prop :=
  let k i := (F i).k
  let m i := glass (F i)
  Tendsto k U atTop →
  ∀ (t : Therm)
    {κ : Type} [Finite κ] {ι : α → Type} [∀ i, Finite (ι i)]
    (B : ∀ i, DigitBand (ι i))
    (lead : ∀ i, κ ↪ ι i) (d : α → ℕ) (D : ℝ)
    (z : ∀ i, κ → Labels (B i) → ℂ)
    (a : ∀ i, (F i).A (Labels (B i))) (time : α → ℝ≥0),
  0 ≤ D →
  Like U k (fun i => (Digit.val : ℝ) ^ d i) →
  (∀ᶠ i in U, Blocks (lead i) (d i) D (z i)) →
  (∀ᶠ i in U, Lower t.l (a i)) →
  (∀ b, Pass U k k m t.u a (fun i => z i b)) →
  (∀ᶠ i in U, t.width ≤ time i) →
  let s i := ((F i).A.readRay (fine (B i) (lead i) (d i))).flow (time i) (a i)
  (∀ᶠ i in U, Lower t.l (s i)) ∧
  ∃ j : ∀ i, Labels (B i) → κ → DigitRing (d i),
    (∀ᶠ i in U, exactDigit (B i) (lead i) (d i) (j i)) ∧
    (∀ b {β : Type} (key : α → β),
      Pass U k key m t.u a (fun i => z i b) →
      Pass U k key m t.u s (fun i x => fraction (j i x b))) ∧
    (∀ b, Tendsto (fun i =>
      (m i).fee t.u (s i) (cycl (k i) (fun x => j i x b)) / √(Real.log (k i))) U (𝓝 0)) ∧
    Tendsto (fun i => wetCost (F i) (j i) (s i) t.u / √(Real.log (k i))) U (𝓝 0)

structure Crossings : Prop where
  lists : Lists
  notes : Notes
  rail [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
    [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] :
    HodgeSystem F
  translationEstimates [OriginalSpaceLaws] [Digit] {α : Type} (U : Filter α) (F : α → ThermalInput)
    [∀ i, (F i).Policy] [∀ i, Fact (PeriodBounds.FlagTests.FlagTemplateLaws (F i).C)] [∀ i, (F i).MatchedTemperature] :
    TranslationEstimates U F

end Trolley
end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
