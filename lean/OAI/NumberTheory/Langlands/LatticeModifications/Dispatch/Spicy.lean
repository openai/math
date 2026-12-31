module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Savory
public import OAI.NumberTheory.Langlands.LatticeModifications.Duct

/-!
Supply of unary probes.

Sufficient allowances at ordinary unary crown: allow all
accepted crowns (with fit, funding, and same floor).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}

structure Spicy (l : S.Scope q) : Prop where
  savory {s : Spire l} {g : Rise l Unit} {z : g.Tags}
      {D : Diadem g} {k : Crown D}
      {allows : Province l → Prop}
      {c : Census} (hc : c.Basic) (hk : c.accept k)
      (ho : g.Ordinary) (hz : D.Fits z) (hf : D.stamp.Funded)
      (hs : s.q = g.solo z)
      (ha : ∀ D' : Diadem g, ∀ k' : Crown D', c.accept k' → D'.Fits z →
        D'.stamp.Funded → D.floor = D'.floor → allows k'.province) :
    Savory s k.province allows

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
