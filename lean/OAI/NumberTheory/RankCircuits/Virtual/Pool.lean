module

public import OAI.NumberTheory.RankCircuits.Virtual.Quote
public import OAI.NumberTheory.RankCircuits.Chip.Interface
public import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Mean probe pricing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : Config.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : Config S K α} {d : Config S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

structure Pool (C : Config.Costs S K) (v : FinEmb K p) where
  I : Type 1
  eng : I → Eng S v
  E : Mean I
  agree {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (h : c.Valid) :
    ∃ f : I → ℝ, (∀ i, (eng i).cost c 0 = f i) ∧
      Mean.Bounded f ∧ C.cost (.fin ⟨p,v⟩) c = E.avg f

lemma pool (a : Agree C v) : Nonempty (Pool C v) := by
  let : Infinite (Row S (Cp p)) := ⟨fun _ => rows_infinite S (Cp p) (toFinite _)⟩
  obtain ⟨I,eng,E,h⟩ := a (Row S (Cp p))
  exact ⟨⟨I,eng,E,h⟩⟩

omit [NumberField K] in
lemma intV (v : FinEmb K p) : Integral v := finEmb_norm_le_one v

namespace Pool
variable (P : Pool C v) [Finite α] [Nonempty α]

def bill (c : Config S K α) (ts) (i) := (quote (P.eng i) c ts).toReal

def price (c : Config S K α) (ts) := P.E.avg (P.bill c ts)

lemma info (hc : Valid c ts) :
    Mean.Bounded (P.bill c ts) ∧ ∀ i, quote (P.eng i) c ts = P.bill c ts i := by
  obtain ⟨f,zero,b,-⟩ := P.agree c hc.config
  obtain ⟨r,h⟩ := quote_upper (intV v) hc
  have lo (i) : f i ≤ quote (P.eng i) c ts := by rw [← zero]; exact quote_lower _ hc
  have hi (i) : quote (P.eng i) c ts ≤ ↑(f i + r) := by rw [EReal.coe_add, ← zero]; exact h _
  have eq (i) : quote (P.eng i) c ts = P.bill c ts i :=
    (EReal.coe_toReal ((hi i).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (lo i)).ne').symm
  refine ⟨b.sandwich (b.add (.const r)) ?_ ?_,eq⟩
  · intro i; rw [← EReal.coe_le_coe_iff, ← eq]; exact lo i
  · intro i; rw [← EReal.coe_le_coe_iff, ← eq]; exact hi i

lemma cost (j : Impl v ts t) (hc : Valid c ts) (i) :
    (P.eng i).cost c t = P.bill c ts i :=
  (j.quote _ hc).symm.trans ((P.info hc).2 i)

lemma base (hc : c.Valid) : P.price c 0 = C.cost (.fin ⟨p,v⟩) c := by
  obtain ⟨f,h,-,a⟩ := P.agree c hc
  have e : P.bill c 0 = f := funext fun i =>
    EReal.coe_injective ((P.cost .zero ⟨hc,by simp⟩ i).symm.trans (h i))
  rw [price,e,a]

variable [Finite β] [Nonempty β]

lemma le_fee (hc : Valid c ts) (hd : Valid d us) {b : ℝ}
    (h : ∀ E : Eng S v, quote E c ts ≤ quote E d us + b) :
    P.price c ts ≤ P.price d us + b := by
  rw [price,price, ← P.E.const b, ← P.E.add]
  refine P.E.mono (P.info hc).1 ((P.info hd).1.add (.const b)) (fun i => ?_)
  rw [← EReal.coe_le_coe_iff,EReal.coe_add, ← (P.info hc).2, ← (P.info hd).2]
  exact h _

lemma le_tape (hc : Valid c ts) (hd : Valid d us) (j : Impl v ts t) (k : Impl v us u) {b : ℝ}
    (h : ∀ E : Eng S v, E.cost c t ≤ E.cost d u + b) :
    P.price c ts ≤ P.price d us + b :=
  P.le_fee hc hd fun E => by rw [j.quote E hc,k.quote E hd]; exact h E

lemma eq_tape (hc : Valid c ts) (hd : Valid d us) (j : Impl v ts t) (k : Impl v us u)
    (h : ∀ E : Eng S v, E.cost c t = E.cost d u) : P.price c ts = P.price d us := by
  unfold price
  apply congrArg _
  funext i
  apply EReal.coe_injective
  rw [← P.cost j hc, ← P.cost k hd]
  exact h _

end Pool
end OAI.NumberTheory.RankCircuits.Virtual
