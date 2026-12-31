module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTape
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceAPI
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Expense and transport

Paper 7. A transport is a nonexpanding map taking candidates to
candidates, decreasing their net expense and preserving readings (more
generally, decreasing misses) on a common set of paid registers.
There are such transports lifting and retracting across extensions
of the finite board.

The net expense is cost minus rear baseline. For an application to
independence, we also use an offset variant, relative to an arbitrary
reference state on each tape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {X Y : L}
  {s s' : Set Slot} {b c d : Board}

/-- On values supported in s, the assignment y improves x. -/
def Cedes (s : Set Slot) (x : State G X) (m : X → Ω)
    (y : State G Y) (n : Y → Ω) : Prop :=
  ∀ ⦃A : AL⦄ (r : Em G A) {f : Ω → A}, ReadsOnly s f →
    miss r y (f ∘ n) ≤ miss r x (f ∘ m)

namespace Cedes

variable {x : State G X} {m : X → Ω} {y : State G Y} {n : Y → Ω}

lemma mono (h : Cedes s x m y n) (hs : s' ⊆ s) : Cedes s' x m y n :=
  fun _ r _ hf => h r (hf.extend hs)

lemma refl : Cedes s x m x m := fun _ _ _ _ => le_rfl

lemma trans {Z : L} {z : State G Z} {o : Z → Ω} (h : Cedes s x m y n)
    (h' : Cedes s y n z o) : Cedes s x m z o :=
  fun _ r _ hf => le_trans (h' r hf) (h r hf)

lemma sees (h : Cedes s x m y n) {A : AL} {r : Em G A} {f : Ω → A}
    (hf : ReadsOnly s f) (hs : Sees r x (f ∘ m)) : Sees r y (f ∘ n) := by
  rw [sees_iff] at hs ⊢
  exact le_antisymm ((h r hf).trans_eq hs) (miss_nonneg ..)

lemma actual (h : Cedes s x m y n) {Q} (hq : Supported s Q)
    (ha : Actual x m Q) : Actual y n Q :=
  fun t ht => h.sees (hq.reads t ht) (ha t ht)

lemma near (h : Cedes s x m y n) {Q ε} (hq : Supported s Q)
    (ha : Near x m Q ε) : Near y n Q ε :=
  fun t ht => le_trans (h t.r (hq.reads t ht)) (ha t ht)

end Cedes

def bill (δ : ℝ) (x u : State G X) : ℝ :=
  lon x - lon u + δ * dist x u ^ 2

@[simp] lemma bill_zero (δ : ℝ) (x : State G X) :
    bill δ x 0 = cost δ x := by simp [bill,cost]

abbrev Tape.Space (T : Tape s) (B : Bank) := State B.geo T.A.lab

def Transfer (B : Bank) (s : Set Slot)
    (T : Tape b.slots) (h : ℝ) (u : T.Space B)
    (U : Tape c.slots) (k : ℝ) (v : U.Space B) : Prop :=
  ∃ f : T.Space B → U.Space B,
    (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
    (∀ x, Cedes s x T.draw (f x) U.draw) ∧
    ∀ x, Ready B b h x T.draw →
      Ready B c k (f x) U.draw ∧
      ∀ δ : ℝ, 0 ≤ δ →
        bill δ (f x) v - base B c k δ ≤ bill δ x u - base B b h δ

namespace Transfer

variable {T : Tape b.slots} {h : ℝ} {u : T.Space B}
    {U : Tape c.slots} {k : ℝ} {v : U.Space B}

lemma mono (e : Transfer B s T h u U k v) (hs : s' ⊆ s) :
    Transfer B s' T h u U k v := by
  obtain ⟨f,d,hf,r⟩ := e
  exact ⟨f,d,fun x => (hf x).mono hs,r⟩

lemma refl : Transfer B s T h u T h u :=
  ⟨id,fun _ _ => le_rfl,fun _ => .refl, fun _ h => ⟨h,fun _ _ => le_rfl⟩⟩

lemma trans {V : Tape d.slots} {l : ℝ} {w : V.Space B}
    (e : Transfer B s T h u U k v) (e' : Transfer B s U k v V l w) :
    Transfer B s T h u V l w := by
  obtain ⟨f,df,hf,rf⟩ := e
  obtain ⟨g,dg,hg,rg⟩ := e'
  refine ⟨g ∘ f,fun x y => le_trans (dg _ _) (df x y),fun x => (hf x).trans (hg _),?_⟩
  intro x hx
  obtain ⟨r,h⟩ := rf x hx
  obtain ⟨p,h'⟩ := rg _ r
  exact ⟨p,fun δ hd => le_trans (h' δ hd) (h δ hd)⟩

lemma carry (e : Transfer B s T h 0 U k 0) {δ} (hd : 0 ≤ δ)
    {x : T.Space B} (hx : Ready B b h x T.draw) :
    ∃ y : U.Space B, Cedes s x T.draw y U.draw ∧ Ready B c k y U.draw ∧
      cost δ y - base B c k δ ≤ cost δ x - base B b h δ := by
  obtain ⟨f,_,hf,r⟩ := e
  obtain ⟨ry,e⟩ := r _ hx
  exact ⟨f x,hf _,ry,by simpa only [bill_zero] using e δ hd⟩

end Transfer

/-- The transport theorems, also accessed by the chain argument. -/
class TransportAPI (B : Bank) : Prop where
  lift {b c : Board} (T : Tape b.slots) (U : Tape c.slots)
    (hbc : b ≤ c) {h k : ℝ} (hk : h ≤ k) :
    Transfer B b.slots T h 0 U k 0
  retract {b c : Board} (T : Tape b.slots) (U : Tape c.slots)
    (hbc : b ≤ c) (h : ℝ) :
    Transfer B b.slots U h 0 T h 0

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
