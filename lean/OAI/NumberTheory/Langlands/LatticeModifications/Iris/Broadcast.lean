module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Realm

/-!
# Uniform dealer, PG visibility

Our bid predicates are simply the `Promising` condition at every
eligible unary Crown on a site. Thus a broadcast gives the local Wind
condition trivially. The content is Coverage, proved separately via
the geometric prize factory and the uniform forecast.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}


abbrev Unbiased (s : Spire l) := ∀ d, s.q.Balanced d
abbrev Low (s : Spire l) (n : Unbiased s) := Rise.single s.q.shape n

def broadcast (S : FieldSetup F) (c : Census) : Dealer S where
  wins p q u v b :=
    0 < S.clock.totalDim →
    S.clock.Bold p q.order u →
    ∀ (l : S.Scope p) (s : Spire l), s.q.shape = q → s.w = v → s.Rational →
      s.Sane → ∀ (n : Unbiased s) (D : Diadem (Low s n)), D.Fits (fun _ => s.q.tag) →
      ∀ k : Crown D, c.accept k →
      ∀ a : Airspace s, Promising a k.province u b

theorem broadcast_wind {c : Census}
    {n : Unbiased s} {D : Diadem (Low s n)}
    {k : Crown D} (hk : c.accept k)
    (hd : 0 < S.clock.totalDim)
    (hr : s.Rational) (hs : s.Sane) (hf : D.Fits (fun _ => s.q.tag))
    (a : Airspace s) :
    Wind a k.province (broadcast S c) :=
  fun _ hu _ w => w hd hu _ _ rfl rfl hr hs n D hf k hk a

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
