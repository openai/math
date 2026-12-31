module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Today

/-!
# Duplex rates via the annual
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

namespace Recipe

open Filter
variable {q : Annual s p O H} {r : Recipe q D} {h : Heading D ι}

open scoped Topology

namespace Valid

variable {x : Qty} {a b : D}
    (g : r.Valid h) (v : q.Ready)
include g v

lemma free (z : r.zone x a) (k) :
    OrdFree s x (r.duo.cut a k) :=
  fun _ _ w => (v.stock _ _ _ (g.post z w)).free _ (g.due v z k)

variable [WageKit]

lemma quote (z : h.live x a) (A m) (w : OrdMark s x A m) :
    Tendsto (plateQuote s (r.duo.hi a) (r.duo.lo a) A m) s.U.f
      (𝓝 (q.income (r.aperture a) A)) :=
  ((WageKit.ledger v).report (g.post (g.live z).1 w)).quote _ (g.fee_live z w.toMark)

lemma quote_zero (z : h.live x a) (e : s.pad = 0) :
    r.duo.Quote s x a (q.rate * (q.W * O.gross (r.z (s.here x) a))) := by
  intro A m w
  rw [← Station.variety_eq (Station.variety_near w.width) e]
  exact g.quote v z A m w

lemma low (z : r.zone x a) :
    OrdLE s x (r.duo.lo a) (r.duo.hi a) :=
  fun _ _ w =>
    ((WageKit.ledger v).report (g.post z w)).anti _ _
      (g.valid z) (g.due v z true) (Orchard.le_addC _ v.window.le)

lemma kill (z : r.zone x a) :
    OrdLE s x ((r.duo.hi a).push p.τ) (r.duo.lo a) :=
  fun _ _ w =>
    ((WageKit.ledger v).report (g.post z w)).kill _ (g.valid z)

lemma anti (z : r.zone x a) (t : r.zone x b) (e : h.relax a b) (k) :
    OrdLE s x (r.duo.cut a k) (r.duo.cut b k) := by
  obtain ⟨ap,i⟩ := g.relief e
  rw [map_sub,sub_eq_zero] at ap
  have le : r.due b k ≤ r.due a k := by
    conv_rhs => rw [← add_sub_cancel b a, due_add]
    exact fun c => le_add_of_nonneg_right (i c)
  change OrdLE s x (q.plate (r.aperture a) _) _
  rw [ap]
  intro A m w
  exact ((WageKit.ledger v).report (g.post t w)).anti _ _
    (g.due v t k) (g.due v z k) le

lemma rates : r.duo.Rates s h where
  white := g.white
  zone z := (g.live z).1
  low := g.low v
  anti := g.anti v
  kill z := g.kill v (g.live z).1
  bounded z _ _ w :=
    ⟨_, (g.quote v z _ _ w).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ zero_lt_one))⟩

end Valid

end Recipe

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
