module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Valid.Rates

/-!
# Fee shift authorizes a scalar
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {v : Viewer M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

namespace Recipe.Beam

variable {q : Annual s v.lamp O H} {r : Recipe q D} {h : Heading D ι}
    {c : Sun M} {d : D} {t : ℝ} {kill : Bool} (b : r.Beam c d t kill)
    {x : Qty} {a : D}

include b

lemma wedge (a : D) :
    r.aperture (a+d) = r.aperture a := by
  rw [map_add,b.aperture,add_zero]

lemma cut (a k) :
    r.duo.cut (a+d) k = q.plate (r.aperture a) (addC (r.due a k) t) := by
  change q.plate _ _ = _
  rw [due_add,b.fee,b.wedge]
  rfl

variable (g : r.Valid h)
include g

lemma sends (u : q.Ready) (z : r.zone x a) (k) :
    OrdLE s x (c.image v (r.duo.cut a k)) (r.duo.cut (a+d) k) := by
  rw [b.cut]
  exact fun _ _ w => (b.shift z).le (g.post z w) _ (g.due u z k)

lemma mono (z : r.zone x a) :
    OrdLE s x (r.duo.cut a false ⊓ c.preimage v (r.duo.cut (a+d) true)) (r.duo.cut a true) := by
  rw [b.cut]
  exact fun _ _ w => (b.shift z).ge (g.post z w) _ (g.valid z)

variable [WageKit] [Balance] (u : q.Ready)
include u

lemma kills (z : r.zone x a) (k : kill = true) :
    OrdLE s x (c.image v (r.duo.hi a)) (r.duo.lo a) := by
  intro A m w
  have f := g.post z w
  apply Balance.trans ((b.shift z).le f _ (g.valid z))
  exact ((WageKit.ledger u).report f).anti _ _ (g.due u z true)
    ((g.valid z).shift u.sound (b.shift z).nonneg)
    (fun _ => add_le_add le_rfl (b.kill k))

lemma pays :
    c.Pays s h r.office d kill where
  raises := b.raises
  sends := b.sends g u
  kills := b.kills g u
  mono z _ := b.mono g (g.live z).1
  epi {x a} z l A m w := by
    have zx := (g.live z).1
    have lx := (g.live l).1
    have q₁ := g.quote u z A m w
    have q₂ := g.quote u l A m w
    rw [b.wedge] at q₂
    exact Balance.fog.epi A m (r.duo.hi a) (r.duo.lo a) (r.duo.hi (a+d)) (r.duo.lo (a+d)) c _
      (g.low u zx A m w) (g.low u lx A m w)
      (g.kill u zx A m w) (g.kill u lx A m w) q₁ q₂
      (b.sends g u zx false A m w)
      (b.sends g u zx true A m w)
      (b.mono g zx A m w)

end Recipe.Beam

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
