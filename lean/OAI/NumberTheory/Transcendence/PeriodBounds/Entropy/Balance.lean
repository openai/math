module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.CompressionBounds
public import OAI.NumberTheory.Transcendence.Entropic.P.TV

/-!
# Restoring exact balance

Certificate of asymptotic alignment. EntropyLimits normalized by counting
probability. Credits as in D.Stock, D.Compression.Pack and Entropic.P.TV.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Repertoire

open OAI.NumberTheory.Transcendence.Schanuel.Compression (Scale Word words width_word)
open Compression OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet

variable [Digit] {ι : Type} {S : Scale ι} {X Y Z : Type} [Alphabet X]

def Balanced (f : X → Y) : Prop :=
  ∀ a b, Nat.card {x // f x = a} = Nat.card {x // f x = b}

def miss (P Q : Cut X) (d : P.K → Q.K) : ℝ :=
  (unif X).prob fun x => d (P.key x) ≠ Q.key x

def skew (P Q : Cut X) (d : P.K → Q.K) : ℝ :=
  ((unif P.K).map d).TV (unif Q.K)

structure CutAlignment (F : Filter ι) {W : ι → Type} [∀ i, Alphabet (W i)]
    (P Q : ∀ i, Cut (W i)) (d : ∀ i, (P i).K → (Q i).K)
    (D : ∀ i, (P i).K → (Q i).K) (σ : ∀ i, Equiv.Perm (W i)) : Prop where
  vanishes : Tendsto (fun i => skew (P i) (Q i) (d i)) F (𝓝 0)
  exact : ∀ᶠ i in F,
    Nat.card (Q i).K ≤ Nat.card (P i).K ∧
    Balanced (D i) ∧
    ∀ x, D i ((P i).key x) = (Q i).key (σ i x)
  changes : Tendsto (fun i => (unif _).prob (fun x => D i x ≠ d i x)) F (𝓝 0)
  moves : Tendsto (fun i => (unif _).prob (fun x => σ i x ≠ x)) F (𝓝 0)

omit [Digit] in
structure Restorable : Prop where
  chart [Digit] {X Y : Type} [Alphabet X] (f : X → Y) (h : Balanced f) :
    ∃ (P : Cut X) (e : P.K ≃ Y), f = e ∘ P.key
  small [Digit] {X : Type} [Alphabet X] (P Q : Cut X) (d : P.K → Q.K)
      (h : miss P Q d < 1/2) :
    Nat.card Q.K ≤ Nat.card P.K
  aligns [Digit] {ι : Type} (F : Filter ι) {W : ι → Type} [∀ i, Alphabet (W i)]
      (P Q : ∀ i, Cut (W i)) (d : ∀ i, (P i).K → (Q i).K)
      (h : Tendsto (fun i => miss (P i) (Q i) (d i)) F (𝓝 0)) :
    ∃ D σ, CutAlignment F P Q d D σ

open OAI.NumberTheory.Transcendence.Schanuel.Compression (wordProd)

/-- Product representatives in D2. Partition here as in
D.Compression.Block. -/
def PairedData : Prop :=
  ∀ [Digit] {ι : Type} (S : Scale ι) {X Y A B : Type} [Alphabet X] [Alphabet Y]
    (f : X → A) (g : Y → B) (P : Cards S X) (Q : Cards S Y),
    Clear P f → Clear Q g →
    Clear (S := S) (fun i => ((P i).prod (Q i)).pre (wordProd X Y (S.length i)))
      (Prod.map f g)

end OAI.NumberTheory.Transcendence.PeriodBounds.Repertoire
