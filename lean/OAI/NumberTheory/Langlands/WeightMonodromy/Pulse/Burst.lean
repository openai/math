module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Deal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Digits
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Heat

/-!
# Bursts and polarization

A burst has a package of context demands (`Deal`) and produces
an integral output. Polarization over digit interval `[a,b)`
asks that, in the zoom lab,

* the deal's pool **reveals** a scalar reading of the output
  through precision `a`, and
* if we add the scalar reading through precision `b`, we obtain
  context price at least budget plus the digit fee over that interval,
  up to allowed loss.

Loss includes the purchase fee, capacity deficits of field prices, etc.

Applications add requirements on readings on the output guaranteed
by the asks (not just the zoom pool); also a width bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT NumberField Real

/-- Reduction on literals. -/
def digits {K : GField} (p : Nat.Primes) (n : ℕ) :
    (Ω → 𝓞 K) →+* (Ω → Word K p n) where
  toFun x := red K p n ∘ x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add ..
  map_mul' _ _ := funext fun _ => map_mul ..

abbrev Warm {B : Bank} {X : Type} (m : Model B) (H : ℝ) (x : Ω → X) : Prop :=
  m.Tap (fun _ => H) x

def Web.L (W : Web) : ℝ := log (W.p : ℕ)

lemma Web.L_pos (W : Web) : 0 < W.L :=
  log_pos (by exact_mod_cast W.p.prop.one_lt)

def bill (W : Web) (K : GField) (H : ℝ) (n : ℕ) :=
  K.d * (n*W.L) * chi W.δ H

lemma bill_zero (W K H) : bill W K H 0 = 0 := by simp [bill]

lemma bill_add (W K H a b) :
    bill W K H (a+b) = bill W K H a + bill W K H b := by
  simp [bill,add_mul,mul_add]

@[ext]
structure Burst (W : Web) (K : GField) where
  deal : Deal W
  out : Ω → 𝓞 K

namespace Burst

variable {W : Web} {K : GField} (x : Burst W K)

abbrev dig (n : ℕ) : Ω → Word K W.p n :=
  digits W.p n x.out

def req (H : ℝ) (n : ℕ) : Ctx (W.B W.z) :=
  x.deal.pool ⊓ fun m => Warm m H (x.dig n)

/-- Return in excess of budget. -/
def gain (H : ℝ) (n : ℕ) :=
  price W.δ (x.req H n) - x.deal.budget

def Clear (H : ℝ) (n : ℕ) : Prop :=
  ∀ m, x.deal.pool m → Warm m H (x.dig n)

structure Good (s : Set ℕ) : Prop where
  good : x.deal.Good s
  uses : Uses s x.out

structure Polar (s : Set ℕ) (H : ℝ) (a b : ℕ) (loss : ℝ) : Prop where
  le : a ≤ b
  good : x.Good s
  clear : x.Clear H a
  bound : bill W K H b - bill W K H a - loss ≤ x.gain H b

instance : Zero (Burst W K) := ⟨⟨0,0⟩⟩
instance : Add (Burst W K) :=
  ⟨fun x y => ⟨x.deal+y.deal,x.out+y.out⟩⟩

variable {x} {y : Burst W K}

@[simp] lemma deal_zero : deal (0 : Burst W K) = 0 := rfl
@[simp] lemma out_zero : out (0 : Burst W K) = 0 := rfl

@[simp] lemma deal_add (x y : Burst W K) : (x+y).deal = x.deal + y.deal := rfl
@[simp] lemma out_add (x y : Burst W K) : (x+y).out = x.out + y.out := rfl

lemma dig_add (x y : Burst W K) (n : ℕ) :
    (x+y).dig n = x.dig n + y.dig n := map_add ..

instance : AddCommMonoid (Burst W K) where
  add_zero _ := Burst.ext (add_zero _) (add_zero _)
  zero_add _ := Burst.ext (zero_add _) (zero_add _)
  add_assoc _ _ _ := Burst.ext (add_assoc ..) (add_assoc ..)
  add_comm _ _ := Burst.ext (add_comm ..) (add_comm ..)
  nsmul := nsmulRec

variable {ι : Type*}

lemma deal_sum (I : Finset ι) (x : ι → Burst W K) :
    (∑ i ∈ I, x i).deal = ∑ i ∈ I, (x i).deal :=
  map_sum (⟨⟨deal,deal_zero⟩,deal_add⟩ : Burst W K →+ Deal W) x I

lemma out_sum (I : Finset ι) (x : ι → Burst W K) :
    (∑ i ∈ I, x i).out = ∑ i ∈ I, (x i).out :=
  map_sum (⟨⟨out,out_zero⟩,out_add⟩ : Burst W K →+ _) x I

variable {s t : Set ℕ} {H : ℝ} {a b n : ℕ}

lemma Clear.req_eq (hx : x.Clear H n) : x.req H n = x.deal.pool :=
  inf_eq_left.mpr hx

lemma Good.zero [Market W] : Good (0 : Burst W K) s :=
  ⟨Deal.Good.zero,ReadsOnly.const _⟩

lemma Good.add [Market W] (hx : x.Good s) (hy : y.Good s) : (x+y).Good s :=
  ⟨hx.good.add hy.good, hx.uses.map₂ hy.uses (· + ·)⟩

lemma Good.mono (hx : x.Good s) (h : s ⊆ t) : x.Good t :=
  ⟨hx.good.mono h,hx.uses.mono h⟩

lemma Good.merge [Market W] (hx : x.Good s) (hy : y.Good t) : (x+y).Good (s ∪ t) :=
  (hx.mono Set.subset_union_left).add (hy.mono Set.subset_union_right)

lemma Good.uses_dig (hx : x.Good s) (n) : Uses s (x.dig n) :=
  hx.uses.map _

lemma Polar.mono {L} (hx : x.Polar s H a b L) (h : s ⊆ t) :
    x.Polar t H a b L :=
  ⟨hx.le,hx.good.mono h,hx.clear,hx.bound⟩

lemma Polar.weaken {L L'} (hx : x.Polar s H a b L) (h : L ≤ L') :
    x.Polar s H a b L' :=
  ⟨hx.le,hx.good,hx.clear,(sub_le_sub le_rfl h).trans hx.bound⟩

end Burst
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
