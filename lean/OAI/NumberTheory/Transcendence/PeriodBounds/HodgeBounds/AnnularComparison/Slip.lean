module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins

/-!
Hedge within *Arithmetic estimates* Lemma H.4 proof: binning lemma with arbitrary
 M as in L15047ff, exact rebalancings.
 Purely for metric geometry of manuscripts; project credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slip

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Bins Compression Filter Topology

def Binning : Prop :=
  ∀ [Digit] {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
    {f : X → Y} {g : X → Z}, Fair f → Fair g →
    ∀ {ι : Type} {F : Filter ι} [F.NeBot] {b : ι → ℕ}
      {M : ι → Type} [∀ i, Alphabet (M i)],
      Tendsto b F atTop →
      ((∀ᶠ i in F, Nat.card (M i) = 1) ∨
        (∃ r < (unif X).CE f g, Tendsto (fun i => width (M i) / b i) F (𝓝 r))) →
      (∀ᶠ i in F,
        width (M i) / b i ≤ (unif X).CE f g ∧
        Nat.card (M i) ∣ Nat.card (Str Y (b i)) ∧
        Nat.card (M i) * Nat.card (Str Z (b i)) ∣ Nat.card (Str X (b i))) ∧
      ∃ a : ∀ i, Str Y (b i) → M i, (∀ᶠ i in F, Fair (a i)) ∧
        Tendsto (fun i => error (fun x => (a i (words f (b i) x), words g (b i) x))) F (𝓝 0)

structure Rebalancings : Prop where
  /-- Can rebalance any assignment that's nearly independent
      and uniform. Pointwise, so also with vanishing errors. -/
  marginal :
    ∀ [Digit] {X Y Z M : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet M]
      {f : X → Y} {g : X → Z}, Fair f →
      Nat.card M ∣ Nat.card Y → ∀ a : Y → M,
      error a ≤ error (fun x => (a (f x), g x)) ∧
      ∃ a' : Y → M, Fair a' ∧ changed a a' ≤ error a ∧
        error (fun x => (a' (f x), g x)) ≤
          changed a a' + error (fun x => (a (f x), g x))
  pair :
    ∀ [Digit] {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
      {f : X → Y} {g : X → Z}, Fair f → Fair g →
      Nat.card (Y × Z) ∣ Nat.card X →
      ∃ σ : Equiv.Perm X, Fair (fun x => (f (σ x), g x)) ∧
        changed σ id ≤ error (fun x => (f x, g x))
  coarse :
    ∀ [Digit] {X Y Z T : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet T]
      {f : X → Y} {g : X → Z} {σ : Equiv.Perm X},
      Fair (fun x => (f (σ x), g x)) →
      ∀ {u : Z → T}, Fair u →
      Fair (fun x => (f (σ x), u (g x))) ∧
      error (fun x => (f x, u (g x))) ≤ changed σ id
  patch :
    ∀ [Digit] {X Y : Type} [Alphabet X] [Alphabet Y] {f g : X → Y}, Fair f → Fair g →
      ∃ σ : Equiv.Perm X, (∀ x, f x = g x → σ x = x) ∧ ∀ x, f x = g (σ x)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slip
