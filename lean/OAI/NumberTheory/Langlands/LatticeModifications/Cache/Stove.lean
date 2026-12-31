module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff

/-! # Stove: criterion and tester ray boost for bounded extension -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory DG Lab Filter

section

variable {R X Y : DGCat.{0}} [Stable R] [Stable X] [Stable Y]
variable (P : Price X.triCat) (j : Enh R X)

structure PipeWorks (Q : Price Y.triCat) : Prop where
  criterion (F) : Pipe P j Q F ↔ Flue P j Q F
  pointwise {K : Shape} (F : Enh R (K ⤇ Y)) :
    (∀ i, Pipe P j Q ((vert _ i).enh.comp F)) →
    ∃ G : Enh X (K ⤇ Y),
      (∀ i, P.MapBounded Q ((vert _ i).enh.comp G).h) ∧ Nonempty (G.comp j ≅ F)
  reflect {Z : DGCat.{0}} [Stable Z] (Q' : Price Z.triCat) (L : Enh Y Z) (F : Enh R Y) :
    Q.Display Q' L.h → Q'.DirectComplete → Pipe P j Q' (L.comp F) → Pipe P j Q F

variable {ι : Type} (S : Test ι)

/-- Pipe test on a ray of packet evaluations. -/
def Smokes (Q : Price Y.triCat) (F : Enh R (S.Rep Y)) : Prop :=
  ∃ h : ι → ℚ, S.cone.Pos (qr h) ∧ ∀ᶠ t : ℚ in atTop,
    ∃ x : S.Packet, S.rank x = 1 ∧ S.label x = t • h ∧
      Pipe P j Q ((S.atPacket Y x).enh.comp F)


structure Stove (P : Price X.triCat) (j : Enh R X) : Prop where
  works {Y : DGCat.{0}} [Stable Y] {Q : Price Y.triCat} :
    Q.DirectComplete → PipeWorks P j Q
  whole {Y : DGCat.{0}} [Stable Y] {Q : Price Y.triCat} {ι : Type} {S : Test ι}
    {d} {F : Enh R (S.Rep Y)} {ok z} :
    Q.Complete → S.Rich d → Smokes P j S Q F → z ∈ S.cone.tube →
    Pipe P j ((S.venue Q ok).P.price z) F
  boost {Y Z : DGCat.{0}} [Stable Y] [Stable Z] {Q : Price Y.triCat} (T : Price Z.triCat)
    (L : Enh Y Z) {ι : Type} {S : Test ι} {d} {F : Enh R (S.Rep Y)} :
    Q.DirectComplete → Q.Display T L.h → T.Complete → S.Rich d → Smokes P j S Q F →
    ∀ i, Pipe P j Q ((vert _ i).enh.comp F)

end

class StoveLaw : Prop where
  stove {R X : DGCat.{0}} [Stable R] [Stable X] {P : Price X.triCat} {j : Enh R X} :
    Hearth P j → Stove P j

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
