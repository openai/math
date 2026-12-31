module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.KiteMill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Kite-span law

Extend `Flies` and `Lifts` to stamp pairs of any same limiting scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I}

namespace Kite

structure Spans (s : Station I) (p : Lamps M) (B : Provider M) : Prop where
  support {a b r t} : a.Scaled s t → b.Scaled s t → BankZone s.U r →
    (B a b r).Rig fun f => f.Uses s.U r
  firm {a b r t} : a.Scaled s t → b.Scaled s t → BankZone s.U r →
    ∀ x c, Draftable s x c → a.Fits s c → b.Fits s c →
      (B a b r).Rig fun {u v} f =>
        Swarm s x (u.mul c) ∧ Swarm s x (v.mul c) ∧ (f.wr c).Neutral s p
  lifts {a b r t} : a.Scaled s t → b.Scaled s t → BankZone s.U r →
    ∀ x c, Draftable s x c → a.Fits s c → b.Fits s c →
    ∀ P : Plate p, Squeeze s x x P P →
      (B a b r).Rig fun f => (f.wr c).Fills s P P

def Mill.Wide (f : Mill) :=
  ∀ {I} {M : Machine I} {s : Station I} {p : Lamps M},
    Aboard s p → Spans s p (f.provider s M)

end Kite

variable {s : Station I} {p : Lamps M}

theorem Stamp.Balanced.both {a b : Stamp M} (h : Balanced s a b) :
    ∃ t, a.Scaled s t ∧ b.Scaled s t := by
  have k := tendsto_bounded h.1.scale_bound (.of_forall fun i =>
    mul_nonneg ((s.s i).unit_pos _).le (Bench.rank_nonneg ..))
  exact ⟨_,⟨h.1,k⟩,h.2.1,k.congr' h.2.2⟩

namespace Kite.Spans

variable {B : Provider M}

theorem flies (h : Spans s p B) : Flies s p B where
  support b := by obtain ⟨_,a,c⟩ := b.both; exact h.support a c
  firm b := by obtain ⟨_,a,c⟩ := b.both; exact h.firm a c

theorem lift (h : Spans s p B) {x} {P : Plate p} (g : Squeeze s x x P P) :
    Lifts s B x P := by
  intro a b r ba hr c hc ac bc
  obtain ⟨_,u,v⟩ := ba.both
  exact h.lifts u v hr x c hc ac bc P g

end Kite.Spans

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
