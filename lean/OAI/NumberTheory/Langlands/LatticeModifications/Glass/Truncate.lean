module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stucco

/-!
# Trim arch net off a full set
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Station

variable {A : Badges} {k : ℕ} {a : Badge} {N : Plinth r.v k}
open scoped Classical

private abbrev Leaf (r : Station I l y) (a : Badge) (i : I) :=
  Σ n : ℕ, (Fin n → AutoSpace S.n F) ×
    ((b : Badge) → Fin n → Fin (r.mixes i a b))

lemma truncate (s : r.Stucco U A k a N)
    {P : I → Prop} (h : ∀ᶠ i in U.f, P i) :
    ∃ s' : r.Stucco U A k a N, ∀ i, Fin (s'.n i) → P i := by
  let w : ∀ i, Leaf r a i := fun i =>
    if P i then ⟨_, s.label i, s.branch i⟩
    else ⟨0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
  refine ⟨{
    n := fun i => (w i).1
    label := fun i => (w i).2.1
    branch := fun i => (w i).2.2
    ratio := s.ratio
    tier := ?tn
    count := ?ct
    counts := ?cs
    recenter := ?rc
  }, ?trim⟩
  case trim =>
    intro i
    change Fin (w i).1 → _
    by_cases hi : P i
    · exact fun _ => hi
    · simp [w, hi]
  case tn =>
    obtain ⟨n, hn⟩ := s.tier
    refine ⟨n, ?_⟩
    filter_upwards [hn, h] with i g p
    unfold w
    rw [ite_eq_left p]
    exact g
  case ct =>
    refine s.count.congr' ?_
    filter_upwards [h] with i p
    simp [w, p]
  case cs =>
    intro b e ε he
    filter_upwards [s.counts b e ε he, h] with i g p
    unfold w
    rw [ite_eq_left p]
    exact g
  case rc =>
    intro B sub flight b fast
    filter_upwards [s.recenter B sub flight b fast, h] with i g p
    unfold w
    rw [ite_eq_left p]
    exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
