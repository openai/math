module

public import OAI.NumberTheory.Langlands.LatticeModifications.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.ArrayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Trim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.Vessel
public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Fee

/-!
# Two charges in one year

Price a pair of affordable batches (visits), at two scope readings of
a single word. Use the two different recipes:

* false: full reserve and height u;
* true: reserve omitting the pair of workers at k, and height half u.

We seek high rank for the **full** coupons of these visits taken
together. In length at width u we earn:

1. false, most of full fare times u;
2. on top of that, the gain from true, via a meter (vessel) on
   the pair of workers omitted in making the second batch.
   Despite earning with both readings in the same window,
   we get about half fare times u again!

Here we fix n (visit tier), width u, and year i.
We assume pricing on this meter and low spill cost.
See `Pair.high_rank`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open Supply Rates

variable [GenericKit.{0}] [VelocityKit.{0}] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

/-- Two stations with a common word and design but potentially different scopes.
Readings true and false. Only static terrain is needed. -/
structure Pair (S : FieldSetup F) (o : Outpost B) (I : Type) where
  l : Bool → S.Scope o.p
  y : ℕ → S.QuakeShape
  colors : Col → S.clock.Color
  side : Col → Bool
  v : ∀ j, Venue (l j) y
  U : UFrame I
  A : Badges
  z : I → Badge → ℕ
  b : Badge

variable {o : Outpost B} {I : Type}

namespace Pair

open CategoryTheory.Langlands

variable (p : Pair S o I)

abbrev t (j) : Terrain (p.l j) p.y :=
  ⟨p.colors, p.side, p.v j⟩

abbrev row (j) : Station I (p.l j) p.y :=
  Terrain.land (fun _ => p.t j) (p.t j) p.z

abbrev sched := (p.t true).sched

abbrev cap (P : Reserve) (j) :=
  (p.row j).capsule (fun _ => o.vox) B.gears P p.A

abbrev Cuts (i) := o.Cuts S (p.A.withZoom (p.z i))
abbrev m (i) := (Terrain.lens (p.z i)).micro p.b

-- Both units and masses are the same at the two readings.
abbrev unit (i) := (p.cap ⊤ true).unit i
abbrev mass (i) := (p.cap ⊤ true).mass i

abbrev salary := p.sched.wage Badge.chip ⊤ p.A
abbrev fare (i) := p.salary * p.unit i

abbrev rest (k : ℕ) := omitWorker p.b k

/-- Scale factor of the two meter workers. -/
abbrev scale (i) := (p.m i).tail ^ 2

/-- Full unit and mass vs those on the rest (eventual identities). -/
structure Scales (k : ℕ) (i : I) : Prop where
  mass : p.mass i = p.scale i * (p.cap (p.rest k) true).mass i
  unit : p.unit i = p.scale i * (p.cap (p.rest k) true).unit i

structure Visit (j : Bool) (i : I) where
  L : ℕ
  x : Fin L → (p.row j).poses p.A i

variable {p} {j : Bool} {i : I}

namespace Visit

variable (v : p.Visit j i)

def full (a : Fin v.L) : p.Cuts i := (p.cap ⊤ j).cut i (v.x a)
def group := Finset.univ.sup v.full

/-- Mass budget (for the entire visit) and admissibility (at each pose). -/
def Affordable (n : ℕ) (C : ℝ) : Prop :=
  (∀ a, (p.row j).Allows p.A n i (v.x a)) ∧ v.L * p.mass i ≤ C * p.unit i

abbrev window (u) := Finset.univ.sup fun a => genRed u (v.full a)

/-- Total coupon rank (on the rest, i.e. omitting the meter workers). -/
def bulk (k) := ∑ a, rk ((p.cap (p.rest k) j).cut i (v.x a))

lemma window_le (u) : v.window u ≤ genRed u v.group := by
  apply Finset.sup_le
  intro a ha
  exact genRed_mono u (Finset.le_sup ha)

end Visit

abbrev ratio (j : Bool) : ℝ := if j then 1 / 2 else 1
abbrev plan (p : Pair S o I) (k : ℕ) (j : Bool) : Reserve := if j then p.rest k else ⊤

abbrev Visit.Packs (v : p.Visit j i) (k n : ℕ) (u C : ℝ) :=
  Batch (p.row j) p.A (p.cap (p.plan k j) j)
    (ratio j) (0.99 * p.salary) n u C i v.x

variable {k n : ℕ} {u C : ℝ}

lemma Visit.Packs.affordable {v : p.Visit j i}
    (h : v.Packs k n u C) (s : p.Scales k i) : v.Affordable n C := by
  refine ⟨fun a => (h.ready a).allows, ?_⟩
  cases j
  · exact h.cost
  · rw [s.mass, s.unit, mul_left_comm, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h.cost (sq_nonneg _)

variable {v : ∀ j, p.Visit j i}

lemma earns_full (h : (v false).Packs k n u C) :
    0.99 * u * p.fare i ≤ rk ((v false).window u) := by
  have e := h.earns
  simp only [ratio, Bool.false_eq_true, ↓reduceIte, one_mul, genTail_self] at e
  rw [show 0.99 * u * p.fare i = u * (0.99 * p.salary) * p.unit i by unfold fare; ring]
  exact e

lemma earns_rest (h : (v true).Packs k n u C) (s : p.Scales k i) :
    (0.99 * 0.99 / 2) * u * p.fare i ≤
      0.99 * p.scale i * rk (Finset.univ.sup fun a =>
        spend (u / 2) (genRed u ((p.cap (p.rest k) true).cut i ((v true).x a)))) := by
  have e := h.earns
  simp only [genTail, show u - ratio true * u = u / 2 by change u - 1 / 2 * u = _; ring] at e
  have nn : 0 ≤ 0.99 * p.scale i := mul_nonneg (by norm_num) (sq_nonneg _)
  rw [fare, s.unit]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e nn)
  change _ = 0.99 * p.scale i *
    (1 / 2 * u * (0.99 * p.salary) * (p.cap (p.rest k) true).unit i)
  ring

abbrev spill (p : Pair S o I) (u i) := p.scale i * super (p.m i) * (2 * u)

variable {f : Fleet B.rates o.p}

abbrev Paid (p : Pair S o I) (f : Fleet B.rates o.p) (k n : ℕ) (u : ℝ) (i : I) :=
  Hive.Charges f p.l (p.y p.b.slot) (p.side p.b.col) (p.colors p.b.col)
    (S.levels n) n (gauge n) (gauge n) k p.b.chip (p.m i) u

lemma gain (vessel : Vessel) (has : f.has o.vox)
    (hb : p.b ∈ p.A) (hu : 0 < u)
    (h : ∀ j, (v j).Packs k n u C)
    (s : p.Scales k i) (paid : p.Paid f k n u i) :
    (0.99 * 0.99 / 2) * u * p.fare i ≤
      gap ((v true).window u) ((v false).window u) +
        p.spill u i * ((v true).bulk k + (v false).bulk k) := by
  refine le_trans (earns_rest (h true) s) ?_
  let D : Vocalist B.rates o.p o.C := ⟨o.tuner, _, o.choir, _, o.vocal⟩
  refine vessel D Badge.chip (Terrain.lens (p.z i)) p.A p.b hb k (v := p.v)
    (M := 0.99 * p.scale i) (err := p.spill u i)
    (fun _ => p.sched) (fun j => (v j).L) (fun j => (v j).x) hu ?_
  have mem : p.b.slot ∈ p.A.slots := Finset.mem_image_of_mem _ hb
  refine paid o.vox has (I := Σ j, Fin (v j).L) Sigma.fst (fun j => (p.v j).tag p.b.slot)
    (fun z => ((v z.1).x z.2).site p.sched p.b mem) ?_ (fun _ => p.sched.score p.b)
  intro z
  have ready := (h z.1).ready z.2
  exact ⟨ready.label _ hb, ready.clear _ hb, ready.shallow _ hb⟩

/-- High rank in one year. -/
theorem high_rank (vessel : Vessel) (has : f.has o.vox)
    (hb : p.b ∈ p.A) (hu : 0 < u) (hf : 0 ≤ p.fare i)
    (h : ∀ j, (v j).Packs k n u C)
    (s : p.Scales k i) (paid : p.Paid f k n u i)
    (low : ∀ j, p.spill u i * (v j).bulk k ≤ 0.01 * u * p.fare i) :
    1.4 * p.fare i ≤ rk ((v true).group ⊔ (v false).group) := by
  apply le_of_mul_le_mul_left _ hu
  rw [← max_eq_left hu.le, ← rk_genRed, max_eq_left hu.le]
  apply le_trans _ (rk_mono (sup_le
    (((v true).window_le u).trans (genRed_mono u le_sup_left))
    (((v false).window_le u).trans (genRed_mono u le_sup_right))))
  have g := gain vessel has hb hu h s paid
  rw [gap_eq] at g
  linarith only [mul_nonneg hu.le hf, low true, low false, earns_full (h false), g]

end Pair
end OAI.NumberTheory.Langlands.LatticeModifications.Wand
