module

public import OAI.NumberTheory.ShaFiniteness.Flags.Lives

/-!
# Blocks of independent cuts

Interface between tensorization, the edge argument and thermal packing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

universe u

/-- To each set of addresses, a closed sublattice of "cuts supported on those addresses";
independence means multiplicativity of rank of intersection for disjoint supports. -/
structure BlockSystem (L : Type u) [RankLat L] where
  total_eq : total L = 1
  lattice : Set ℕ → CompleteSublattice L
  mono : Monotone lattice
  indep {A B : Set ℕ} (h : Disjoint A B) {x y : L} (hx : x ∈ lattice A) (hy : y ∈ lattice B) :
    len (x ⊓ y) = len x * len y

namespace BlockSystem

variable [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)

/-- A flag is supported on `A` iff all its upper cuts are. -/
abbrev On (A : Set ℕ) (x : F L) : Prop := Lives (S.lattice A) x

lemma On.mono {S : BlockSystem L} {A B : Set ℕ} (h : A ⊆ B) {x : F L} (hx : S.On A x) :
    S.On B x := fun t => S.mono h (hx t)

lemma on_indic {A : Set ℕ} {x : L} : S.On A (indic x) ↔ x ∈ S.lattice A := lives_indic

lemma on_closed (A : Set ℕ) : IsClosed {x | S.On A x} := lives_closed_F _

lemma on_zero (A : Set ℕ) : S.On A 0 := lives_zero _

lemma on_anchor (A : Set ℕ) (s : ℝ) : S.On A (anchor s) := lives_anchor _ _

namespace On
variable {S} {A : Set ℕ} {x y : F L}

lemma shift (hx : S.On A x) (s : ℝ) : S.On A (shift x s) := Lives.shift hx s

lemma dil (hx : S.On A x) (s : ℝ) : S.On A (dil s x) := Lives.dil hx s

lemma inf (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊓ y) := Lives.inf hx hy

lemma sup (hx : S.On A x) (hy : S.On A y) : S.On A (x ⊔ y) := Lives.sup hx hy

lemma cadd (hx : S.On A x) (hy : S.On A y) : S.On A (cadd x y) := Lives.cadd hx hy

lemma chord (hx : S.On A x) (hy : S.On A y) (t) : S.On A (chord x y t) := Lives.chord hx hy t

end On
end BlockSystem
end OAI.NumberTheory.ShaFiniteness
