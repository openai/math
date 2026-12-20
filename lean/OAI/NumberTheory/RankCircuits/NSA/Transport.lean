module
public import OAI.NumberTheory.RankCircuits.NSA.Legal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-- Transport of data along an index equality, when using lawful families.
No restriction on legal domains or their universe. -/
def transport {A : Sort u} (B : A → Sort v) {a b} (h : a = b) (x : B a) : B b :=
  h ▸ x

@[simp] theorem transport_rfl {A : Sort u} {B : A → Sort v} (a : A) (x : B a) :
    transport B (rfl (a:=a)) x = x := rfl

@[legal] theorem plot_transport {I : Probe} {A : I → Sort u}
    (B : ∀ i, A i → Sort v) {S : Space} [∀ i t, Law (B i t) S]
    {a b : ∀ i, A i} (h : ∀ i, a i = b i) (x : ∀ i, B i (a i)) (hx : Plot x) :
    Plot (fun i => transport (B i) (h i) (x i)) := by
  obtain rfl : a = b := funext h
  exact hx

end OAI.NumberTheory.RankCircuits.NSA
