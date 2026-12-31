module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Stationery
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Customers
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Year currents: price balance and dribble

Specialize the economic hypotheses to actual applicants and
the mask pick. Their uniformities in the words, near the widths and
aperture, are what allows us to pass to the annual form.

The dribble assumption itself is for the compatible sale only;
charge and heat calculations can exploit raw quantities, using
the fact these sales preserve gross.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}
variable {R : Turret} {f : Frame Ω R} {u : e.O.Sale}
variable {Q : Floor r h e} {paint : Worth.Paint S r} {k : R.Pick}
variable {i j : R.Aperture} {A B C : R.Year I → Tokens}

lemma Customer.noble (c : Customer r A) :
    ∀ᶠ t in R.U.f, Clerk.Noble r (A ∘ Prod.mk t) := by
  filter_upwards [c.solo, c.steady] with t s b
  exact s.imp id (And.intro b)

lemma Customer.nonneg (c : Customer r A) :
    0 ≤ temp (wide R r) A :=
  ge_of_tendsto c.tendsto (c.steady.mono fun _ p =>
    ge_of_tendsto p.attained.tendsto
      (p.plain.mono fun _ h i => Rat.cast_nonneg.mpr (h.nonneg i)))

lemma fromSale {a} (h : u.reprice.Valid a) : e.O.Valid a := { h with }

lemma aglow {x a} (h : u.reprice.Live x a) : e.O.Live x a :=
  { h with valid := fromSale h.valid }

lemma ordinary (q : Q.Basic) (hu : e.Usable u) (x) :
    u.reprice.gross x = e.O.gross x :=
  (hu.gross x).trans (q.eagle.usable.gross x).symm

lemma Frame.Good.area (g : f.Good) (k : R.Pick) (t) :
    f.area t (k t) = Worth.mass Ω (f.spot k t) := g.mass t _

namespace Floor.Basic

variable (q : Q.Basic) (g : f.Good)
include q g

lemma charged (price : Clerk.PriceTest r Q.D e paint Q.Z) (hu : e.Usable u)
    (a : (f.leaf e paint k).Applicant i A) :
    (Q.calendar paint f k u).Charged i A := by
  intro b live w hw
  rw [ordinary q hu]
  refine (price R.U _ _ _ _ _ _ g.late (g.tiny k)
    (Drift.tendsto i) a.pos a.toCustomer.noble a.toCustomer.tendsto
    a.wide b (fromSale live.valid) w hw).congr ?_
  intro y
  dsimp only
  rw [← g.area]
  rfl

lemma dribble [PrintingKit] (pays : Q.Permits paint f k u)
    (a : (f.leaf e paint k).Applicant i A) :
    (Q.calendar paint f k u).Dribble i A := by
  intro b c p vb vc le leak ε hε
  obtain ⟨X, hx, J, hj, D⟩ :=
    pays.dribble a.toCustomer.nonneg a.pos a.wide b c p
      (fromSale vb) (fromSale vc) le leak ε hε
  rw [← f.map_filter, eventually_map] at D
  have wx := (a.toCustomer.tendsto_badge q) hx
  have o := a.toCustomer.page q
  refine R.U.eventually_prod.mpr ?_
  filter_upwards [D, (Drift.tendsto i) hj, R.U.eventually_prod.mp wx, R.U.eventually_prod.mp o]
    with t H j x ok
  filter_upwards [H _ j, x, ok] with l Hl x o
  change _ ≤ _ * f.area t (k t)
  rw [g.area]
  exact Hl _ o.1 x

lemma glazed [PrintingKit] (heat : Worth.Heat r Q.D e paint Q.Z (f.filter k))
    (slack : Slack r) (hu : e.Usable u)
    (m : (f.leaf e paint k).Mates i A j B C) {a}
    (ha : u.reprice.Live ((f.leaf e paint k).pigment i A) a) :
    (Q.calendar paint f k u).Glazed i A j B C a := by
  intro b hb cushion w hw
  have l := m.left.toCustomer
  have r' := m.right.toCustomer
  have c := m.product.toCustomer
  obtain ⟨n, d, Z, dim, H⟩ :=
    heat l.nonneg r'.nonneg m.left.pos m.right.pos a b (aglow ha) (aglow hb) cushion w hw
  refine ⟨n, d, Z, dim, fun κ hκ => ?_⟩
  obtain ⟨X, hx, Y, hy, T, hi, U, hj, D⟩ := H κ hκ
  rw [← f.map_filter, eventually_map] at D
  have ev := ((l.page q).and (r'.page q)).and (c.page q)
  have cat := m.cat_pay.and (m.lag q slack)
  have wx := (l.tendsto_badge q).eventually (eventually_mem_set.mpr hx)
  have wy := (r'.tendsto_badge q).eventually (eventually_mem_set.mpr hy)
  have eall := (ev.and cat).and (wx.and wy)
  rw [ordinary q hu]
  refine R.U.eventually_prod.mpr ?_
  filter_upwards [D, (Drift.tendsto i) hi, (Drift.tendsto j) hj, R.U.eventually_prod.mp eall]
    with t H yaw pan E
  filter_upwards [H _ yaw _ pan, E] with o h ⟨⟨⟨⟨p, q⟩, r⟩, cat, lag⟩, x, y⟩
  obtain ⟨z, μ, pos, le, bound, warm⟩ := h _ _ _ p.1 q.1 r.1 cat lag x y
  refine ⟨z, μ, pos, le, ?_, ?_⟩
  · change _ ≤ _ * f.area t (k t)
    rw [g.area]
    exact bound
  · have ys : (Drift.seq i t : ℝ) + Drift.seq j t = (Drift.seq (i + j) t : ℝ) := by
      rw [Drift.seq_add, Pi.add_apply, Rat.cast_add]
    rw [ys] at warm
    exact warm

end Floor.Basic
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
