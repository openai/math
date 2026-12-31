module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Measure
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Spin

/-!
# Vacuum session at a frozen epoch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open Filter

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {r : I → RateCard} {c : ∀ i, Cost (N i)}

    {w : ∀ i, Weave (N i) Badge} {V : ℕ → (Col → ℝ) → ℝ}
    {vol : (Col → ℝ) → ℝ} {j : Job} {t : Tune}

lemma session (p : S.Legible d T)
    (x : T.kit.tokens.card * (dials d).drift ≤ 1)
    (f : S.Fine d T t (g j))
    (a : S.Aligned d T V vol j)
    {w₀ : ∀ i, Weave (N i) Badge}
    (h : Soot.Yield U (T.shelf S.face) t r c w S.arity V)
    (q : Oracle U (T.shelf S.face) j.t r c w₀ V)
    (k : ∀ᶠ i in U.f, (w₀ i).b = (w i).b)
    (s : ∀ᶠ i in U.f, Installation T.badges (c i) (w i)) :
    ∀ᶠ i in U.f, S.Session d T (r i) (c i) (w i) vol j := by
  have m : ∀ᶠ i in U.f, ∀ A ∈ T.kit.tokens.powerset,
      S.Measure d T (r i) (c i) (w i) vol j A :=
    (eventually_all_finset _).mpr fun A _ => measure p a h q k s A
  have n : ∀ᶠ i in U.f, ∀ A ∈ T.kit.tokens.powerset, ∀ B ∈ T.kit.tokens.powerset,
      S.Pair d T (r i) (c i) (w i) j A B :=
    (eventually_all_finset _).mpr fun A u => (eventually_all_finset _).mpr fun B v =>
      pair p f h (mem_powerset.mp u) (mem_powerset.mp v)
  filter_upwards [setup j p x q k s,m,n] with i z m n
  exact ⟨z,fun y => m _ (mem_powerset.mpr y),
    fun y t => n _ (mem_powerset.mpr y) _ (mem_powerset.mpr t)⟩

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
