module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Store

/-!
# Placards

A placard carries a pair of unary receipt recipes for each year. It is
ambient over a banner (constant shape and two slots) and each year a
terrain and sigil word. We use juxtaposition at a common center,
with the two ports on each side fixed in advance.

Here we take **actual** receipts, as raw cuts in the generic fibre.
Form an era, taking the ultralimit at finite normalized rank.
We can then assemble the joint cut tested by all eligible receipts,
called here the **gift**. Its good behavior is under an upper bound
on the era rank for the span of any finite number of receipts.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}

/-- Unary receipt recipes on the shipment. -/
structure Placard (o : Outpost B) {l : S.Scope o.p} (b : Banner l a)
    (T : I → Terrain l (fun _ => a)) (s : I → Shipment) where
  x (i : I) (c : b.Center (T i).venue) (foot : Blot S) (price : ℝ) : o.Cuts S (s i).x
  z (i : I) (c : Option (((T i).venue.quake b.z).String false)) (foot : Blot S) (price : ℝ) :
    o.Cuts S (s i).y

variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}


abbrev venues {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    (T : I → Terrain l y) := fun i => (T i).venue

section
variable (o T s)

abbrev actualTariff (U : UFrame I) : Tariff U (fun i => o.Cuts S (s i).w) where
  fee i := (T i).unit B.gears (s i).w
  nonneg := Eventually.of_forall fun _ => (Terrain.unit_pos ..).le
  base _ := by simp

end

abbrev budget (μ : ℝ) (Ω : Plaque S) := μ * area Ω

namespace Placard
variable (P : Placard o b T s)

def receipt (i : I) (p : Portico S) (q : Fare) (c : b.Center (T i).venue) : o.Cuts S (s i).w :=
  (s i).actual S o (P.x i c (p.left b.w) q.1)
    (P.z i (b.centerZ _ c) (p.right b.w) q.2)

def sale (d : b.Plaint (venues T)) (i : I) : o.Cuts S (s i).w :=
  P.receipt i d.port d.q (d.c i)

variable (U : UFrame I)

def coupon (d) := (actualTariff o T s U).val (P.sale d)

def gift (Ω : Plaque S) :=
  store (fun d : {d // Banner.Plaint.Good d U Ω} => P.coupon U d.val)


end Placard

namespace Tariff

omit [GenericKit]

variable {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
  {U : UFrame I} (t : Tariff U L) {D : Type*}

/-- Upper bound for every finite span of a family of cuts. -/
def Upper (g : D → ∀ i, L i) (R : ℝ) : Prop :=
  ∀ (s : Finset D), ∀ ε > 0, ∀ᶠ i in U.f, rk (s.sup (fun d => g d i)) / t.fee i ≤ R + ε

variable {t} {g : D → ∀ i, L i} {R : ℝ}

lemma Upper.paid (h : t.Upper g R) (d) : t.Paid (g d) :=
  ⟨R + 1, by simpa using h {d} 1 one_pos⟩

lemma Upper.stores (h : t.Upper g R) : Stores (fun d => t.val (g d)) R := by
  intro s
  refine le_of_forall_pos_le_add fun ε e => ?_
  exact le_of_tendsto
    (Tariff.Tracks.finset_sup (s := s) fun d _ => (h.paid d).tracks).tendsto_rk (h s ε e)

lemma upper_of_bound {k : t.Space} (e : rk k ≤ R)
    (p : ∀ d, t.Paid (g d)) (h : ∀ d, t.val (g d) ≤ k) :
    t.Upper g R := by
  intro s ε hε
  have le : rk (s.sup fun d => t.val (g d)) ≤ R :=
    Stores.of_bound h e s
  exact (Tracks.finset_sup (s := s) fun d _ => (p d).tracks).tendsto_rk.eventually
    (ge_mem_nhds (lt_add_of_le_of_pos le hε))

end Tariff


namespace Placard

variable (P : Placard o b T s) (U : UFrame I)

/-- Upper clause on FG receipts. -/
def Invests (μ : ℝ) :=
  ∀ Ω, (actualTariff o T s U).Upper
    (fun d : {d // Banner.Plaint.Good d U Ω} => P.sale d.val)
    (budget μ Ω)

/-- Sequence of representatives for the gift. -/
def Earns (Ω : Plaque S) (k) :=
  (actualTariff o T s U).Tracks k (P.gift U Ω)

lemma exists_earns (Ω : Plaque S) : ∃ k, P.Earns U Ω k :=
  ⟨_,(actualTariff o T s U).tracks_rep _⟩

namespace Invests

variable {P U} {μ : ℝ} (h : P.Invests U μ)
  {Ω : Plaque S} {d : b.Plaint (venues T)}
include h

lemma tracks (g : d.Good U Ω) :
    (actualTariff o T s U).Tracks (P.sale d) (P.coupon U d) :=
  ((h Ω).paid ⟨_,g⟩).tracks

variable [U.CI]

lemma upper (g : d.Good U Ω) : P.coupon U d ≤ P.gift U Ω :=
  (h Ω).stores.upper ⟨_,g⟩

lemma bound (Ω : Plaque S) : rk (P.gift U Ω) ≤ budget μ Ω :=
  (h Ω).stores.bound

lemma least {k} (hk : ∀ d, Banner.Plaint.Good d U Ω → P.coupon U d ≤ k) :
    P.gift U Ω ≤ k :=
  (h Ω).stores.least fun d => hk _ d.property

lemma mono : Monotone (P.gift U) :=
  fun _ _ e => h.least fun _ g => h.upper (g.mono e)


lemma gift_le_iff {x k} (t : (actualTariff o T s U).Tracks x k) :
    P.gift U Ω ≤ k ↔
      ∀ d, Banner.Plaint.Good d U Ω →
        Tendsto (fun i => gap (P.sale d i) (x i) / (T i).unit B.gears (s i).w) U.f (𝓝 0) :=
  ⟨fun hk _ g => ((h.tracks g).le_iff t).mp ((h.upper g).trans hk),
    fun hk => h.least fun d g => ((h.tracks g).le_iff t).mpr (hk d g)⟩

end Invests
end Placard
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
