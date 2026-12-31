module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Paying a ray via year-local reels

Schedule all steps achieving an award; this can use the entire account.
A reel, by contrast, is a year-local predicate on coupons.
Combining any number of approved coupons of equal width and fee gives a
`wheel`. If these always win the award in a year family, we can finance the
whole ray. Different reels can back different rays. This is convenient to
synchronize two accounts at a pair of compatible rays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Pillar Supply Filter

variable {I D ι : Type} {M : Machine I} {n : ℕ}

/-- Width- and fee-indexed predicate, at annual scale.
In the main application we'll use Annual.License. -/
structure Award (M : Machine I) (D : Type) where
  wins (x : Qty) (a : D) {Y : I → Tokens} : Button M Y → Prop

structure Stack (s : Station I) (x : Qty) (Y : I → Tokens) : Prop where
  reserve : Forge.Reserve s Y
  steps : ∀ᶠ i in s.U.f, (Y i).Steps
  width : ∀ᶠ i in s.U.f, (Y i).width = x

/-- Year-local button authorization. -/
structure Reel (M : Machine I) (D : Type) where
  pass : Qty → D → ∀ i, ButtonPass (M.R i)

variable [AddCommGroup D] [Module ℚ D]

namespace Award

variable (c : Award M D) (s : Station I) (L : Ledger s.F D ι) (dim : ℕ)


/-- Issued passive steps. Width exact (not rounded). -/
structure Admits (fee : Entry I D) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) : Prop where
  enough : dim < n
  exactYear : fee.year = fun _ => fee.width
  live : L.live fee.width fee.yaw
  stack : ∀ j, Stack s fee.width (Y j)
  plays : ∃ v, Plays s f v ∧ ∀ j, c.wins fee.width fee.yaw (v j)

@[instance_reducible]
def schedule : Schedule M D where
  admits fee := c.Admits s L dim fee

end Award

namespace Reel

variable (r : Reel M D)

def leaf (x : Qty) (a : D) (i) : ButtonPass (M.R i) :=
  fun A v => A.Steps ∧ A.width = x ∧
    (M.bench i).rank v.carrier = 1 ∧ r.pass x a i A v

/-- Composite wreath, number not specified. -/
def Wheel (x : Qty) (a : D) (i) : ButtonPass (M.R i) :=
  fun A v => ∃ n : ℕ, (r.leaf ((n : ℚ)⁻¹ • x) ((n : ℚ)⁻¹ • a) i).Wreath n A v

lemma Wheel.steps {r : Reel M D} {x a i A v} (h : r.Wheel x a i A v) : A.Steps := by
  obtain ⟨n,h⟩ := h
  generalize (n : ℚ) = q at h
  refine Book.Twisted.rec (motive := fun _ A _ _ => Tokens.Steps A) (fun h => h.1) ?_ h
  intro _ _ _ _ _ _ _ e _ _ h g
  cases e.eq
  intro t ht
  exact (Finset.mem_union.mp ht).elim (h t) (g t)

variable (w : Wharf M) (c : Award M D) (dim : ℕ)


/-- Backing criterion on a ray. -/
def Reliable (s : Station I) (x : Qty) (a : D) :=
  ∀ t : ℚ, 0 < t → ∀ {Y : I → Tokens}, Stack s (t • x) Y → ∀ v : Button M Y,
    (∀ᶠ i in s.U.f, r.Wheel (t • x) (t • a) i (Y i) (v i)) →
      c.wins (t • x) (t • a) v

/-- Program. -/
@[instance_reducible]
def forge (x : Qty) (a : D) : Forge M where
  n := dim
  x := x
  allow i k _ := r.pass (mesh k • x) (mesh k • a) i

private lemma ratio (s : Station I) {k} (g : Tendsto k s.U.f atTop) {t : ℚ} (h : 0 < t) :
    ∀ᶠ i in s.U.f, (count (k i) t : ℚ)⁻¹ * t = mesh (k i) := by
  filter_upwards [g.eventually (eventually_ge_atTop t.den)] with i hi
  have h' : (count (k i) t : ℚ) * mesh (k i) = t :=
    (Aligned.den hi).floor h.le
  have ne : (count (k i) t : ℚ) ≠ 0 := left_ne_zero_of_mul (h'.trans_ne h.ne')
  exact (inv_mul_eq_iff_eq_mul₀ ne).mpr h'.symm


private lemma select {V : I → Type} {p : ∀ i, V i → Prop} {l : Filter I} (v : ∀ i, V i)
    (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ f : ∀ i, V i, ∀ᶠ i in l, p i (f i) := by
  classical
  refine ⟨fun i => if a : ∃ x, p i x then a.choose else v i, ?_⟩
  filter_upwards [h] with i hi using by rw [dite_eq_left hi]; exact hi.choose_spec

variable {r w c dim}

/-- For the reel program, we can actually forecast for all growing k,
not requiring a slowness bound. -/
theorem Reliable.admits {s : Station I} {x a} (h : r.Reliable c s x a)
    {L : Ledger s.F D ι} {E k} (lg : L.Valid) (live : L.live x a)
    (g : Tendsto k s.U.f atTop) {t : ℚ} (ht : 0 < t)
    {Y : Fin (dim + 1) → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P}
    (hp : Schedule.SetUp s (rate x a t) Y P)
    (hr : (r.forge dim x a).Runs s E k (fun _ => ()) t f) :
    (c.schedule s L dim).admits (rate x a t) f := by
  have ev : ∀ᶠ i in s.U.f, ∃ v,
      (Forge.mixer f i).Runs (M.bench i).rank v ∧
      ∀ j, r.Wheel (t • x) (t • a) i (Y j i) (v j) := by
    filter_upwards [ratio s g ht, hr] with i hi hri
    obtain ⟨v,hv,wr⟩ := hri
    refine ⟨v,hv,fun j => ⟨_, Book.Twisted.mono (wr j) ?_⟩⟩
    rw [smul_smul, smul_smul, hi]
    rintro A u ⟨ha,o,pass⟩
    exact ⟨ha.steps rfl, ha.width, o, pass⟩
  obtain ⟨v,hv⟩ := select (V := fun i => ∀ j, (M.R i).Mover (Y j i))
    (fun i j => ⟨_,(f j).val i⟩) ev
  have st (j) : Stack s (t • x) (Y j) :=
    ⟨hp.usage.mono (Eventually.of_forall fun i _ hu =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hu⟩),
     hv.mono (fun i hi => (hi.2 j).steps), hp.pay j⟩
  exact ⟨Nat.lt_succ_self _, rfl, lg.live_smul ht live, st, fun j i => v i j,
    hv.mono (fun _ hi => hi.1), fun j => h t ht (st j) _ (hv.mono fun _ hi => hi.2 j)⟩


theorem Reliable.forecast [w.st.U.CI] {x a} (h : r.Reliable c w.st x a)
    {L : Ledger w.st.F D ι} (lg : L.Valid) (live : L.live x a)
    {t : Teller M D} (sched : t.schedule = c.schedule w.st L dim) :
    t.Forecast w x a (r.forge dim x a) := by
  refine ⟨fun _ => (), fun _ _ => rfl, fun _ _ => ?_⟩
  obtain ⟨g,hg⟩ := UFrame.CI.exists_tendsto w.st.U
  refine ⟨g,hg, ?_⟩
  intro k hk _ d hd Y E f hp hr
  rw [sched]
  exact h.admits lg live hk hd hp hr

theorem Reliable.funds [w.st.U.CI] {x a} (h : r.Reliable c w.st x a)
    {L : Ledger w.st.F D ι} (lg : L.Valid) (live : L.live x a)
    {t : Teller M D} (sched : t.schedule = c.schedule w.st L dim)
    (stock : (r.forge dim x a).Stocks w.st w.guard) :
    t.Funds w dim x a (r.forge dim x a) where
  steps := rfl
  axis := ⟨lg.live_nonneg live, lg.live_supports live, one_smul _ _, funext fun _ => one_smul _ _⟩
  stocks := stock
  early _ e := by cases e
  honors := (h.forecast lg live sched).honors

end Reel
end OAI.NumberTheory.Langlands.LatticeModifications.Teller
