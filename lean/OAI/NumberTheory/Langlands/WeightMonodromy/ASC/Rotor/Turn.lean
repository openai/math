module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Ticket
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCost.Cost
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Snowy
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Day
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Dusk

/-! All wind bounds assembled. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

/-- A sufficiently large uniform price constant, in terms of primary
price budget `a`, safety threshold `b` and low-price cost constant `c`. -/
def quota (p : Nat.Primes) (a b c : ℝ) :=
  max (max 10 a) (max (2 * |b| * logPrime p) (lowFactor c))

variable {B : Base} [Ambient B.R] {K : GField}

structure Played (q : ℝ → EpochWire B.R K.G) : Prop where
  slots {w} : 0 < w → Price.IsSlots (q w).bundle 1 w (q w).slot
  good {w} : 0 < w → GoodWire B K (q w) w

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Nat.Primes} {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {n : ℕ}
  {S : Static} {M : Mount S B.R} {C : Climate S}
  {I : Type} [Finite I] {r : Recipe K.G I}
  {q : ℝ → EpochWire B.R K.G} {t : Fork M.r r.stock} {a b c z β τ : ℝ}

theorem turn (hs : Sunshine) (hp : p.val = ℓ)
    (h : M.Valid) (hc : Breeze C)
    (cost : WindCost B (pattern h C) ρ ⊥ c)
    (hq : Played (B := B) q)
    (enc : Encoding ρ n K r) (hf : r.Frame C β) (hb : 1 ≤ β) (ht : 0 < τ)
    (ticket : ∀ d : Drum B.R K, d.toEpochWire = q d.w →
      d.Stable h ∧ d.Ticket h C p ρ n r t τ a b)
    (neutral : t.hot.bundle.Neutral)
    (keep : ∀ s, t.core.Clear (M.trait ((r.palette C).k'.ge s)))
    (cold : ∀ s, t.core.Clear (M.trait ((r.palette C).cold.ge s)))
    (ge : quota p a b c ≤ z) :
    Blows (r.palette C) ((spool q).rate t.core M.trait)
      ((spool q).rate t.full M.trait) z β τ := by
  obtain ⟨⟨ge1, ge2⟩, ge3, ge4⟩ :
      (10 ≤ z ∧ a ≤ z) ∧ 2 * |b| * logPrime p ≤ z ∧ lowFactor c ≤ z := by
    simpa only [quota, max_le_iff] using ge
  have fuel (u : Plate) (ok : u.OK) : (Drum.of q hq.slots u ok).Fuel h r C c :=
    Drum.fuel cost (hq.good ok.age) enc
  refine Snowy.blows ?_ hs h (Breeze.overlay hc hf) neutral keep cold cost.pos hb ht ge4 ?_
  · exact {
      spans := fun u ok => (fuel u ok).spans
      night := fun u ok => (fuel u ok).night cost.pos
      reserve := by

        intro u ok κ pos le
        obtain ⟨stable, L, c', J, _, _, qu, price, _⟩ := ticket (Drum.of q hq.slots u ok) rfl
        exact Drum.dusk hc hf enc.card stable qu price (fuel u ok) cost.pos hb ht pos le
    }
  · constructor
    intro u ok i bound v mono range lip
    let d := Drum.of q hq.slots u ok
    obtain ⟨_, L, c', J, calm, co, qu, price, graph⟩ := ticket d rfl
    have pay := Drum.soak_ping hc enc hf.theta_pos i hp calm.scalar ht
      ((mul_le_mul_of_nonneg_right ge3 d.I.lower_pos.le).trans bound) (graph i)
    exact Drum.day hc hf calm co qu price ht.le i pay ge1 ge2 ⟨v, mono, range⟩ lip

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
