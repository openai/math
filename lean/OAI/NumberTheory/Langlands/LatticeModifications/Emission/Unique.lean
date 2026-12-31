module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-!
# Uniqueness of emission and sample arrows
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable {L : Type} {W : UFrame L} {H H' : L → Type}
variable {Z : ∀ i, UFrame (H i)} {Z' : ∀ i, UFrame (H' i)}
variable {π : (W.bind Z).Reindex U} {π' : (W.bind Z').Reindex V}

class UniqueLaw : Prop where
  emits [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
      {p q s F m n c r r' f g} :
    x.Grown U p s F m → (∀ᶠ i in U.f, (x i).Wide) → y.Grown V q s F n →
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r f →
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r' g → f = g
  samples [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m c f g} :
    x.Choir π p s F m →
    (x.clips π F m).Emulates (eff := F.plainHead.eff) (x.venue U c F m) (x.repeatBook π F m c)
      ((x.scene U F m).gen c) (x.clipRows π F m c) f →
    (x.clips π F m).Emulates (eff := F.plainHead.eff) (x.venue U c F m) (x.repeatBook π F m c)
      ((x.scene U F m).gen c) (x.clipRows π F m c) g →
    f = g

variable [BareLaw] [UniqueLaw] {c : Seal.Mode}

lemma Shift.Air.eq_emit (h : k.Air p q s F m n r)
    {r' f} (e : (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r' f) :
    f = (bareDepot K c).emit k F m n :=
  UniqueLaw.emits h.src h.ignited.wide h.tgt e ((BareLaw.valid K c).emits h)

lemma Years.Choir.eq_scan (h : x.Choir π p s F m)
    {f} (e : (x.clips π F m).Emulates (eff := F.plainHead.eff) (x.venue U c F m)
      (x.repeatBook π F m c) ((x.scene U F m).gen c) (x.clipRows π F m c) f) :
    f = (bareDepot K c).scan x π F m :=
  UniqueLaw.samples h e ((BareLaw.valid K c).sampled h)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
