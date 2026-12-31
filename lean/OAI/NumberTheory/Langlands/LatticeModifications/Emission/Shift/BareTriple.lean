module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Triple

/-!
# Bare triangle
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

variable [BareLaw]

lemma Shift.Air.emits (h : k.Air p q s F m n r) (c) :
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r
      ((bareDepot K c).emit k F m n) :=
  (BareLaw.valid K c).emits h

variable [HallLaw] [DayLaw] [SealLaw]
variable {L : Type} {W : UFrame L} {R : Theme L} {z : Years K R} {d : V.Branch W}
variable {g : Shift y d z} {l : Shift x (b.trans d) z}

lemma Shift.Chains.triple {c} {t o r₂ r₃} (hk : k.Chains g l)
    (a : k.Air p q s F m n r)
    (b : g.Air q t s F n o r₂)
    (e : l.Air p t s F m o r₃)
    (u : (a.emits c).Carries)
    (v : (b.emits c).Carries)
    (w : (e.emits c).Carries) :
    let D := bareDepot K c
    ∃ i : ((D.emit k F m n).h ⋙ (D.emit g F n o).h) ≅ (D.emit l F m o).h, ∀ j,
      i.hom.app (((x.screen U F m).key c).obj j) ≫ (w.iso j).hom =
        (D.emit g F n o).h.map (u.iso j).hom ≫ (v.iso _).hom :=
  Projector.Emits.triple (C := z.screen W F o) (a.src_dense c) (b.tgt.ready.seated c)
    (hk.scope a.matches_calendar b.matches_calendar) b.tailwind.shares
    (a.emits c) (b.emits c) (e.emits c) u v w

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
