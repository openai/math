module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Center
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaComparator

/-! Analytic input for cor:twists.

For weight-two newforms we express central values as periods. The
Dirichlet twist picks out a sign via parity. No primitivity needed.
-/

@[expose] public section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Modular.Weight MumfordTate.CForms.Kuga

structure MellinInput : Prop where
  has (f : Newform 0) {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    HasContinuation (dirichlet f.a χ)
  span {M : ℕ} {T : Elliptic.KSModel M} (S : Space T 0)
    {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι)
    (f : Newform 0) (hM : f.level ∣ M) (hQ : ∀ n, ∃ q : ℚ, f.a n = q)
    (v : ι → ℂ) (hv : S.IsClass r f v)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    center (dirichlet f.a χ) ∈
      Submodule.span qbar (Set.range fun i => v i + χ (-1) * conj (v i))

end OAI.NumberTheory.Transcendence.MixedTate.Twists
