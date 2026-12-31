module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Annual

/-!
# Filling the year cabinet axioms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Mint

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

lemma holds [ScanAPI R] {a q} (h : Eon.Valid q S a)
    (le : A.floor ≤ q.l) (i : R.I) (α : Type) [Finite α] :
    A.Holds (h.reed i α).layer :=
  ⟨ScanAPI.layer (h.reed_valid i α), le⟩

namespace Annual

variable {i : R.I} {a l : ℕ} {α : Type} [Finite α]
  {T : Node.Tower R.k (Years S a l)}
  (C : Annual E i α T)

lemma ready
    (ready : ∀ y, (C.z y).Ready)
    (has : ∀ x y X {Y : A.Cell (C.cabinet.r y).layer},
      ((C.z x).val X).Arrow Y → Y ∈ Set.range (C.z y).val)
    (along : ∀ x y (e : x ≤ y) X Y
      (f : ((C.z x).val X).Arrow ((C.z y).val Y)),
      f.Tracks (C.cabinet.down e) →
        ((C.z x).win X).Along ((C.z y).win Y) (T.step e) f.transplant) :
    C.cabinet.Ready where
  ready := ready
  has _ X := has _ _ X
  directed := inferInstance
  refl x := congrArg Reed.Map.f (x.2.1.down_refl i α)
  trans {x y z} e e' :=
    congrArg Reed.Map.f (x.2.1.down_trans y.2.1 e i α z.2.1 e').symm
  along e := along _ _ e _ _

end Annual
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
