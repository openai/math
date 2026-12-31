module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Boosts
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Slot
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Payment
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.IntegerTest
import OAI.NumberTheory.Langlands.Recording.Record.RecordValid

/-!
# Build the BPencil resource using boosts and the payment lemma

At each record duplicate roots according to the fiber. Supply that
fiber with passive Leases using the repeated capsule layout. The
Boosts hypothesis gives the desired Placards. Right prices extend
from integral axes data by quadraticity, and cut degree bounds follow
from `payment`: for each axis, all β quotes are finite; hence each
cut is chart regular and the sum rule applies to the actual degrees.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open CategoryTheory.Langlands Probability.Langlands

open scoped Ac
open Recording AlignCal Entangle Var

variable {M : ModeAlg} {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
  [Abel C] [Measured C] [LengthComplete C]
  [TensorMeasured C] [Abel N] [Measured N] [TensorExact N]
variable {J σ : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype σ]
variable {S : Stage M N C} {κ : Fin 2 → ℝ} {Pro : Provenance C}
  {sg : Signs τ N} {u : Capsule τ N}
variable {w : Ctx Noise} [Nonempty w.pos] [DecidableEq w.pos]
  {X : σ → C}

private lemma cast_award (b) : (award b : ℝ) = -(2 * bipolar b) := by
  cases b <;> simp [award]

lemma resource (hu : u.Good sg) (hsg : Signs.Closed sg)
    (hf : S.amp.toAF.Scales 1) (hb : Boosts S κ Pro sg)
    (hv : ∀ i j, (u.board S.amp J i j).Valid)
    (p : σ → Equiv.Perm J) (r : Roots S w X) (hr : r.Valid) (q : w.pos → ℝ) :
    ∃ D, Pencil.Resource p (u.panels J) κ Pro r q D := by
  let r' (z : Both J) : Roots S w (rootsIn X p z) :=
    ⟨fun a => r.tail a.1.1, fun a => r.mat a.1.1, fun a => r.enter a.1.1⟩
  have hr' (z) : (r' z).Valid := ⟨fun a => hr.monic a.1.1, fun a => hr.range a.1.1⟩
  choose D hD using fun z =>
    hb (r' z) q (u.stock p z) (u.folds S.amp p z) (u.rates p z) (hr' z)
      (fun a => hu.rate_signs hsg (p a.1.1) a.1.2)
  refine ⟨D, fun z => (hD z).plate, ?_, ?_⟩
  · intro z a
    refine price_of_int 1 ((D z).slope a) (fun i => -(2 * bipolar (z.left i)))
      (fun i => .inr (.inl i)) (fun i => .inr (.inr (p a.1.1 i))) ?_
    intro v
    rw [(hD z).price, rates, hu.rate_price, Both.left_eq a]
    push_cast
    simp only [cast_award, Function.comp_apply]
  · intro U _ g hg
    choose β hbids hreg using fun z => (hD z).covers (hg z)
    have htable : (u.table S.amp X p).Valid :=
      Record.valid_layers _ p _ _ (Both.ordered p) hv
    have pay (j) :=
      payment hu hsg hf htable (U := U) (j := j) (β := fun z => β z j)
        (fun z => hbids z j)
    have ok (z) := hreg z (fun j => (pay j).1 z)
    exact ⟨fun z => (ok z).1, fun j => (pay j).2 _ (fun z => (ok z).2 j)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
