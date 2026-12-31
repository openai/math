module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Candle
public import OAI.NumberTheory.Langlands.UFrame.Slow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Slow-diagonal motion license

Raw ingredient to license an assembled grid at an XP station.

Suppose that, for each sufficiently large fixed refinement `k`, an
eventual pointwise condition on plain passive axis tuples (in test
geometry, inside a fixed Usage reserve) implies walking (`WalksFee`).
Then, for all sufficiently slow refinements (variable across years), this
condition implies paying (`RunsFee`).

Walking checks the cube test and the payment at every ordinary context.
That test class is far too large to diagonalize over. Instead check paying
using the peer principle (only a single context needed per live label). We
supply those test contexts in advance out of the range of the reserved
inventory; since we'll work with rational labels, only countably many
convergences need be covered. Saturation extends these annual error tests
to variable slow refinements.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply Cube
open scoped Ac Topology

/-- A tick is a single year of passive axis data. -/
structure AxisTick {I : Type} (M : Machine I) (n : ℕ) (i : I) where
  words : Fin n → Tokens
  battery : M.N i
  step : ∀ j, Mor battery (M.V i (words j) ⊗ₒ battery)

variable {I ι D : Type} {M : Machine I} {n : ℕ}

namespace AxisTick

instance {i} : Nonempty (AxisTick M n i) :=
  ⟨⟨fun _ => ∅, tUnit _, fun _ => 0⟩⟩

/-- Package ticks over years. -/
abbrev Series (M : Machine I) (n : ℕ) := ∀ i, AxisTick M n i

def Series.Y (t : Series M n) (j : Fin n) (i : I) := (t i).words j

def Series.battery (t : Series M n) : Battery M := fun i => (t i).battery

def Series.f (t : Series M n) (j) : StepOp (t.Y j) t.battery :=
  fun i => (t i).step j

def pack {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) : Series M n :=
  fun i => ⟨fun j => Y j i, E i, fun j => (f j).val i⟩

/-- Annual axis draws only within reserve (`R`), with geometry for a plain step. -/
structure Within (fee : Entry I D) (R : I → Tokens) {i} (t : AxisTick M n i) : Prop where
  subset (j) : t.words j ⊆ R i
  disj : Pairwise (fun j k => Disjoint (t.words j) (t.words k))
  plain (j) : (t.words j).Plain
  width (j) : (t.words j).width = fee.year i
  rank : (M.bench i).rank t.battery = 1

variable {fee : Entry I D} {s : Station I} {R : I → Tokens}

def Inside (U : UFrame I) (R : I → Tokens) {n : ℕ}
    (Y : Fin n → I → Tokens) :=
  ∀ᶠ i in U.f, ∀ j, Y j i ⊆ R i

variable {t : Series M n}

private lemma ok
    (hR : Usage s.U s.K s.F (openLane I) R)
    (nonneg : 0 ≤ fee.width)
    (app : Approaches s.U s.F fee.year fee.width) :
    (∀ᶠ i in s.U.f, Within fee R (t i)) ↔
    Schedule.SetUp s fee t.Y t.battery ∧ Quiet s t.Y ∧ Inside s.U R t.Y := by
  constructor
  · intro h
    have sub : ∀ᶠ i in s.U.f, full t.Y i ⊆ R i := by
      filter_upwards [h] with i hi
      exact Finset.biUnion_subset.2 fun j _ => hi.subset j
    exact ⟨⟨nonneg, app, h.mono fun _ hi => hi.disj, fun j => h.mono fun _ hi => hi.width j,
      h.mono fun _ hi => hi.rank, hR.mono sub⟩, fun j => h.mono fun _ hi => hi.plain j,
      h.mono fun _ hi => hi.subset⟩
  · rintro ⟨h,q,e⟩
    filter_upwards [e, h.disj, eventually_all.2 q, eventually_all.2 h.pay, h.rank]
      with i hi h₁ h₂ h₃ h₄
    exact ⟨hi,h₁,h₂,h₃,h₄⟩

variable {p : Lamps M} (s)

/- Annual errors; definitionally the costs tested in `OrdPay` and `OrdKS`. -/
variable {i : I}

private def spin (p : Lamps M) (t : AxisTick M n i) (j : Fin n) (A B : Tokens) :=
  (p i).eval.map (Insert.one ((M.book i).mul A (t.words j) B) (t.step j))

private def payError (P Q : Plate p) (j : Fin n) (A : I → Tokens) (m : I → Marker)
    (t : AxisTick M n i) : ℝ :=
  let B := A i ∪ t.words j
  let image := (t.spin p j (A i) B).push (P.wr i (A i) t.battery)
  (p i).ν (image.defect (Q.wr i B t.battery)) / s.unit m i

private def cubeError (P Q : Vtx n → Plate p) (A : I → Tokens) (m : I → Marker)
    (k : ℕ) (t : AxisTick M n i) : ℝ :=
  let B a := A i ∪ fill (I := Unit) (fun j _ => t.words j) a ()
  (p i).ν (gap _ (fun a b e => t.spin p e.step.choose (B a) (B b))
    (fun a => (P a).wr i (B a) t.battery)
    (fun a => (Q a).wr i (B a) t.battery) k) / s.unit m i

variable [s.U.CI]
variable (R)
variable (P : ℕ → ∀ i, AxisTick M n i → Prop)

/-- Tuple `t` satisfies pointwise test `P` eventually at refinement `k`. -/
def Pass (k : I → ℕ) (t : Series M n) :=
  Inside s.U R t.Y ∧ (∀ᶠ i in s.U.f, P (k i) i (t i))

variable (fee)

/-- All tuples satisfying `Pass` and in test geometry. -/
def All (k : I → ℕ) (Q : Series M n → Prop) :=
  ∀ t, Pass s R P k t → Schedule.SetUp s fee t.Y t.battery → Quiet s t.Y → Q t

/-- Annual test scores tending to zero at every fixed large
refinement continue to tend to zero at variable slow refinements. -/
private lemma slow_zero
    (hR : Usage s.U s.K s.F (openLane I) R)
    (q : ∀ i, AxisTick M n i → ℝ)
    (h : ∀ᶠ k in atTop, All fee s R P (fun _ => k) fun t =>
      Tendsto (fun i => q i (t i)) s.U.f (𝓝 0)) :
    ∀ᶠ k in s.U.slow, All fee s R P k fun t =>
      Tendsto (fun i => q i (t i)) s.U.f (𝓝 0) := by
  by_cases geo : 0 ≤ fee.width ∧ Approaches s.U s.F fee.year fee.width
  case neg =>
    exact .of_forall fun _ _ _ setup _ => (geo ⟨setup.nonneg,setup.approaches⟩).elim
  obtain ⟨nonneg,app⟩ := geo
  have aux := s.U.tendsto_slow (f := 𝓝 (0 : ℝ)) (fun k i t => Within fee R t ∧ P k i t)
    (fun _ => q) (h.mono fun k hk t ht => by
      obtain ⟨hw,hP⟩ := eventually_and.1 ht
      obtain ⟨setup,quiet,sub⟩ := (ok hR nonneg app).mp hw
      exact hk t ⟨sub,hP⟩ setup quiet)
  filter_upwards [aux] with k hk t ht hs hq
  exact hk t (((ok hR nonneg app).mpr ⟨hs,hq,ht.1⟩).and ht.2)

/-- After clearing the reserve, enough ordinary test contexts remain. -/
def Samples :=
  ∀ x, s.F.White x → ∃ A m, OrdMark s x A m ∧ s.Open A ∧ Fits s A m R

variable {s R}

omit [s.U.CI] in
lemma samples (hs : s.Adjusted)
    (hR : Usage s.U s.K s.F (openLane I) R) : Samples s R := by
  intro x hx
  obtain ⟨A,m,mark,fix,fits⟩ := hs.sample_fixed hR hx
  exact ⟨A,m,mark,fix.1,fits⟩

private lemma countWhite (F : Face) : Set.Countable {x | F.White x} := by
  let f (x : {x // F.White x}) (c : F) := x.val c.val
  have hf : Function.Injective f := by
    intro x y h
    ext c
    by_cases hc : c ∈ F
    · exact congrFun h ⟨c,hc⟩
    · rw [x.property.supports c hc, y.property.supports c hc]
  exact Set.countable_coe_iff.mp (Function.Injective.countable hf)

section
omit [s.U.CI]

private lemma Fits.axis {A m} (h : Fits s A m R)
    {Y : Fin n → I → Tokens} (q : Inside s.U R Y) (j) : Fits s A m (Y j) :=
  h.narrow (q.mono fun _ qi => qi j)

private lemma Fits.full {A m} (h : Fits s A m R)
    {Y : Fin n → I → Tokens} (q : Inside s.U R Y) : Fits s A m (full Y) :=
  h.narrow (q.mono fun _ qi => Finset.biUnion_subset.2 fun j _ => qi j)

end

variable [AddCommGroup D] [Countable D] {d : Duplex p D} {g : Heading D ι}

private lemma pays
    (hR : Usage s.U s.K s.F (openLane I) R)
    (hSamples : Samples s R)
    (peer : d.Peer s g)
    (rates : d.Rates s g)
    (h : ∀ᶠ k in atTop, All fee s R P (fun _ => k) fun t =>
      WalksFee s d g fee.width fee.yaw t.f) :
    ∀ᶠ k in s.U.slow, All fee s R P k fun t =>
      RunsFee s s.Open d g fee.width fee.yaw (fun j => Op.ofStep (t.f j)) := by
  have pay : ∀ᶠ k in s.U.slow, ∀ x ∈ {x | s.F.White x}, ∀ a, d.zone x a → ∀ j c,
      All fee s R P k fun t => Peer.Pay s x (d.cut a c) (d.cut (a+fee.yaw) c) (t.f j) := by
    refine (eventually_countable_ball (countWhite _)).mpr fun x hx => ?_
    refine eventually_countable_forall.mpr fun a => eventually_all.mpr fun ha =>
      eventually_all.mpr fun j => eventually_all.mpr fun c => ?_
    obtain ⟨A,m,mark,open_,fits⟩ := hSamples x hx
    have aux := slow_zero fee s R P hR
      (fun _ => payError s (d.cut a c) (d.cut (a+fee.yaw) c) j A m)
      (h.mono fun _ hk t p hs hq =>
        (hk t p hs hq).pay ha j c A m mark (Fits.axis fits p.1 j))
    filter_upwards [aux] with k hk t p hs hq
    exact ⟨A,m,mark,open_,Fits.axis fits p.1 j, hk t p hs hq⟩
  let hi a (v : Vtx n) := d.hi (a + level v • fee.yaw)
  let lo a (v : Vtx n) := d.lo (a + level v • fee.yaw)
  have cube : ∀ᶠ k in s.U.slow, ∀ x ∈ {x | s.F.White x}, ∀ a,
      (∀ v : Vtx n, g.live (x + level v • fee.width) (a + level v • fee.yaw)) →
      All fee s R P k fun t => Peer.Test s x (hi a) (lo a) t.f := by
    refine (eventually_countable_ball (countWhite _)).mpr fun x hx => ?_
    refine eventually_countable_forall.mpr fun a => eventually_all.mpr fun ha => ?_
    obtain ⟨A,m,mark,open_,fits⟩ := hSamples x hx
    have aux : ∀ᶠ k in s.U.slow, ∀ l, All fee s R P k fun t =>
        Tendsto (fun i => cubeError s (hi a) (lo a) A m l (t i)) s.U.f (𝓝 0) :=
      eventually_countable_forall.mpr fun l =>
        slow_zero fee s R P hR (fun _ => cubeError s (hi a) (lo a) A m l)
          (h.mono fun _ hk t p hs hq =>
            (hk t p hs hq).cube x a ha A m mark (Fits.full fits p.1) l)
    filter_upwards [aux] with k hk t p hs hq l
    exact ⟨A,m,mark,open_,Fits.full fits p.1, hk l t p hs hq⟩
  by_cases raises : d.Raises fee.width fee.yaw
  case neg =>
    -- The fixed-refinement hypothesis then excludes all test tuples.
    have aux := slow_zero fee s R P hR (fun _ _ => 1)
      (h.mono fun _ hk t p hs hq => False.elim (raises (hk t p hs hq).raises))
    filter_upwards [aux] with k hk t p hs hq
    exact False.elim (one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hk t p hs hq)))
  filter_upwards [pay, cube] with k hk h' t p hs hq
  refine (peer.runs t.f hs hq).mpr ⟨raises, fun {x a} ha j c => ?_, fun x a live => ?_⟩
  · exact hk x (rates.white ha) a ha j c t p hs hq
  · have live₀ : g.live x a := by simpa [level] using live (fun _ => false)
    exact h' x (rates.white (rates.zone live₀)) a live t p hs hq

theorem pays_slow
    (hR : Usage s.U s.K s.F (openLane I) R)
    (hs : s.Adjusted)
    (peer : d.Peer s g)
    (rates : d.Rates s g)
    (h : ∀ᶠ k in atTop, ∀ {Y : Fin n → I → Tokens} {E : Battery M}
        (f : ∀ j, StepOp (Y j) E), Schedule.SetUp s fee Y E → Quiet s Y →
        Inside s.U R Y → (∀ᶠ i in s.U.f, P k i (pack f i)) →
          WalksFee s d g fee.width fee.yaw f) :
    ∀ᶠ k in s.U.slow, ∀ {Y : Fin n → I → Tokens} {E : Battery M}
      (f : ∀ j, StepOp (Y j) E), Schedule.SetUp s fee Y E → Quiet s Y →
      Inside s.U R Y → (∀ᶠ i in s.U.f, P (k i) i (pack f i)) →
        RunsFee s s.Open d g fee.width fee.yaw (fun j => Op.ofStep (f j)) := by
  have a := pays fee P hR (samples hs hR) peer rates
    (h.mono fun _ hk t p hs hq => hk t.f hs hq p.1 p.2)
  exact a.mono fun _ hk _ _ f hs hq sub hp => hk (pack f) ⟨sub,hp⟩ hs hq

end AxisTick

section Press

open Stamping

variable {N : Ac.{0}} [Tensor N] {α : Type} {r : Graded N Grade}

private lemma press_token {p : Stamping.Ticket r α} {m} {Y : α → Tokens}
    {x : Turns r Y} (h : Pressed p m x) (j : α) (u : Token) (hu : u ∈ Y j) :
    ∃ s A v, p s A v ∧ u ∈ A := by
  have aux (A : Tokens) (b : Bool) : u ∈ pay A b → u ∈ A := by
    cases b <;> simp [pay]
  induction h with
  | idle => exact False.elim (Finset.notMem_empty _ hu)
  | jewel _ hj => exact ⟨_,_,_,hj,aux _ _ hu⟩
  | add _ _ hj cat ih =>
    rw [← (cat j).eq] at hu
    exact (Finset.mem_union.mp hu).elim ih fun h => ⟨_,_,_,hj,aux _ _ h⟩
end Press

namespace Forge

variable {p : Forge M} {s : Station I} {R : I → Tokens}

lemma Presses.at_guard
    {k} {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E} {t}
    (pr : p.Presses s R k t f) :
    Quiet s Y ∧ AxisTick.Inside s.U R Y := by
  constructor
  · intro j
    filter_upwards [pr] with i hi u hu
    obtain ⟨_,_,_,⟨_,hv⟩,hu⟩ := press_token hi j u hu
    exact hv.1.plain _ hu
  · filter_upwards [pr] with i hi j u hu
    obtain ⟨_,_,_,⟨_,hv⟩,hu⟩ := press_token hi j u hu
    exact hv.1.inside hu

/-- Pressing condition in annual form. -/
private def score (p : Forge M) (s : Station I) (R : I → Tokens)
    (t : ℚ) (k : ℕ) (i) (a : AxisTick M (p.n + 1) i) : Prop :=
  Pressed (fun _ A v => ∃ d, p.Atom s R (fun _ => k) i d A v)
    (fun _ => count k t) (B := a.words) ⟨a.battery, a.step⟩

variable [AddCommGroup D] [Countable D] [s.U.CI] {b : Lamps M}
variable {θ : ℚ →+ Entry I D} {d : Duplex b D} {g : Heading D ι}

/-- To pay for the forged motion at slow refinements, it suffices to walk
pressed columns at each sufficiently large fixed refinement. -/
theorem candles_of_walks
    (hs : s.Adjusted) (peer : d.Peer s g) (rates : d.Rates s g)
    (h : ∀ R, Reserve s R → ∀ t : ℚ, 0 < t → ∀ᶠ k in atTop,
      ∀ {Y : Fin (p.n+1) → I → Tokens} {E : Battery M} (f : ∀ j, StepOp (Y j) E),
        Schedule.SetUp s (θ t) Y E → p.Presses s R (fun _ => k) t f →
        WalksFee s d g (θ t).width (θ t).yaw f) :
    p.Candles s d g θ := by
  intro R hR
  apply s.U.eventually_slow.mp
  refine eventually_countable_forall.mpr fun t => eventually_all.mpr fun ht => ?_
  have diag := AxisTick.pays_slow (θ t) (score p s R t) hR hs peer rates
    ((h R hR t ht).mono fun _ hi _ _ f setup _ _ => hi f setup)
  filter_upwards [diag] with k hk Y E f setup presses
  obtain ⟨q,u⟩ := presses.at_guard
  exact ⟨q,hk f setup q u presses⟩

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
