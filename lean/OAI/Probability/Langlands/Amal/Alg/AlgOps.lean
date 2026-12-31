module

public import OAI.Probability.Langlands.Amal.Alg
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Additive map helpers on slot arrows
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal.Alg

open NumberTheory.Langlands

variable {E D : Type} [Monoid E] [Monoid D] {A : Ac.{0}} {X Y : A}

@[simp] theorem push_zero (u : E →* D) : push u (0 : Arr E X Y) = 0 :=
  (pushAF A u).map_zero _ _

theorem push_sum (u : E →* D) {ι : Type} (s : Finset ι) (f : ι → Arr E X Y) :
    push u (∑ i ∈ s, f i) = ∑ i ∈ s, push u (f i) :=
  (pushAF A u).map_sum s f

end OAI.Probability.Langlands.Amal.Alg
