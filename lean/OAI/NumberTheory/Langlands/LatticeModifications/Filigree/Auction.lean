module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel

/-!
Finite-minute auction for a countable mint roster.

At date n the optimizer checks the first n stages. Accuracy bids need not
be monotone in either parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply KH

namespace Auction

/-- A fixed finite exhaustion. -/
structure Roll (M : Type) where
  part : ℕ → Finset M
  seen (m : M) : ∃ N, ∀ n ≥ N, m ∈ part n

variable {M : Type}

lemma avail (M : Type) [Countable M] : Nonempty (Roll M) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl _ => exact ⟨fun _ => ∅, isEmptyElim⟩
  | inr _ =>
    obtain ⟨g,hg⟩ := exists_surjective_nat M
    refine ⟨fun n => (Finset.range n).image g, fun m => ?_⟩
    obtain ⟨k,rfl⟩ := hg m
    exact ⟨k+1,fun n hn => Finset.mem_image_of_mem g (Finset.mem_range.mpr hn)⟩

def penny (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

abbrev Bids (M : Type) := Finset M → ℝ → Prop

open Classical in
def bestStage (r : Roll M) (N : ℕ) (b : Bids M) : ℕ :=
  Nat.findGreatest (fun n => b (r.part n) (penny n)) N

def Roll.result (r : Roll M) (N : ℕ) (b : Bids M) : Finset M :=
  r.part (bestStage r N b)

structure Sold {I : Type} (l : Filter I) (b : I → Bids M)
    (cert : I → Finset M) : Prop where
  inc (m) : ∀ᶠ i in l, m ∈ cert i
  bids {ε : ℝ} : 0 < ε → ∀ᶠ i in l, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ b i (cert i) δ

lemma Roll.sold (r : Roll M) {I : Type} {l : Filter I}
    {N : I → ℕ} {b : I → Bids M} (hN : Tendsto N l atTop)
    (hb : ∀ R, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, b i R ε) :
    Sold l b (fun i => r.result (N i) (b i)) := by
  classical
  let n i := bestStage r (N i) (b i)
  have pp t : 0 < penny t := by unfold penny; positivity
  have h t : ∀ᶠ i in l, t ≤ n i ∧ b i (r.result (N i) (b i)) (penny (n i)) := by
    filter_upwards [hN.eventually (eventually_ge_atTop t), hb (r.part t) _ (pp t)] with i hn h
    let P k := b i (r.part k) (penny k)
    exact ⟨Nat.le_findGreatest (P := P) hn h, Nat.findGreatest_spec (P := P) hn h⟩
  constructor
  · intro m
    obtain ⟨t,ht⟩ := r.seen m
    exact (h t).mono fun _ hi => ht _ hi.1
  · intro ε he
    obtain ⟨t,ht⟩ := exists_nat_one_div_lt he
    filter_upwards [h t] with i hi
    refine ⟨_, pp _, ?_, hi.2⟩
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr; exact hi.1)).trans ht.le

end Auction

open Auction

namespace District

open Filter Supply PIT KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

variable {g : Rise l Unit} {a : District g} {D : Daylight S} {H : Legend.Patch l}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {T : I → Terrain l y}
  {d : Deck U} {j : ℕ} {F' f : Face} {K : Set S.clock.Color}
  {x : Qty} {b : ℚ} {A : I → Tokens} {n : I → Marker}

omit [VelocityKit] in
def bid (a : District g) (t : Terrain l y) (b : ℚ) {w : Sigils}
    {M : Type} (k : M → o.Cuts S w) : Bids M :=
  fun R ε =>
    rk (R.sup k) ≤ (a.rent (t.sched.pigment w.forget) b + ε) * t.unit B.gears w

omit [VelocityKit] in
lemma from_sale {w : I → Sigils} {M : Type}
    {k : ∀ i, M → o.Cuts S (w i)}
    {offers : I → Bids M} {cert : I → Finset M}
    {v : ∀ i, o.Cuts S (w i)}
    (sale : Sold U.f offers cert)
    (wins : ∀ᶠ i in U.f, offers i ≤ a.bid (T i) b (k i))
    (eq : ∀ᶠ i in U.f, v i = (cert i).sup (k i)) :
    a.Balanced U T b v ∧ (∀ m, ∀ᶠ i in U.f, k i m ≤ v i) := by
  constructor
  · intro ε he
    filter_upwards [eq,wins,sale.bids he] with i eq win ask
    obtain ⟨_,_,le,offer⟩ := ask
    rw [eq]
    refine (win _ _ offer).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl le) ((T i).unit_pos ..).le
  · intro m
    filter_upwards [eq,sale.inc m] with i eq inc
    rw [eq]
    exact Finset.le_sup inc

end District

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
