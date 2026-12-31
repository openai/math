module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.Loom

/-!
# Transporting static probes: API

Will be used both for wide-to-thin grading and sample transfer (and as a
shortcut to internality-only for the kernel column).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom

open PageMatrix

/-- Rectangular matrix is a split monomorphism. -/
def Split {I A R : Type} [Fintype I] [DecidableEq A] [Ring R]
    (c : Matrix I A R) : Prop := ∃ d : Matrix A I R, d * c = 1

variable {B X Y : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
  [MetricSpace Y] [Zero Y] [CAT0Cone Y]

/-- Exact transport of composite probes (and separately of kernels)
assuming the primitive gates transfer.

`basis` and `basic` require no input transport. For a more general
input, assume split mono and transport of the thread. -/
structure Routes {C : Canvas} (rel : (B → X) → Y → Prop)
    (u : B → Loom C X) (v : Loom C Y) : Prop where
  basic : rel (fun p => (u p).basic) v.basic
  probe {A : Type} [Fintype A] [DecidableEq A]
    (cs : ∀ p, Matrix C.Tags A (u p).R) (c : Matrix C.Tags A v.R)
    (hs : ∀ p, Split (cs p)) (h : Split c)
    (th : rel (fun p => (u p).thread (cs p)) (v.thread c)) :
    rel (fun p => (u p).probe (cs p)) (v.probe c)
  basis {A : Type} [Fintype A] (i : A ↪ C.Tags) :
    rel (fun p => (u p).probe (inc i)) (v.probe (inc i))
  ker (Ts : ∀ p, (u p).Stripeˣ) (T : v.Stripeˣ)
    (st : rel (fun p => (u p).stencil (Ts p)) (v.stencil T)) :
    rel (fun p => (u p).ker (Ts p)) (v.ker T)

class LoomAPI : Prop where
  routes {B X Y : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    [MetricSpace Y] [Zero Y] [CAT0Cone Y]
    {C : Canvas} {rel : (B → X) → Y → Prop} {u : B → Loom C X} {v : Loom C Y} :
    Links rel → Moves rel u v → Routes rel u v

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
