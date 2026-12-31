module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Roof

/-!
# Roof over all spaces in a tap
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


class RoofLaw (G : Ground) : Prop where
  meadow (ι : Type) [Finite ι] : ∃ d, Roof (G.meadow ι) d

structure Side (S : Shape R) (m : ℕ) (d : ℕ∞) : Prop where
  x : Roof (S.atlas m) d
  y : Roof (runway S m) d

structure Aisle {D : Setting R} {a : Axle D S} (b : a.Float) (Z : Screen D S)
    (d : ℕ∞) : Prop where
  x : Roof Z.space d
  y : Roof (heat b Z) d

variable (G : Ground)

lemma join {ι κ μ : Type} (e : ι ⊕ κ ≃ μ) :
    ∃ f : G.meadow ι ×ₛ G.meadow κ ⟶ G.meadow μ, OpenImm f := by
  let f : G.meadow ι ×ₛ G.meadow κ ⟶ G.meadow μ := {
    app x := fun t => Sum.elim x.1 x.2 (e.symm t)
    naturality := by
      intro A B r x
      funext t
      change Sum.elim _ _ (e.symm t) = core.map _ _ (Sum.elim _ _ (e.symm t))
      cases e.symm t <;> rfl }
  have : IsIso f := by
    rw [Space.isIso_iff_bijective]
    intro A
    exact ((Equiv.sumArrowEquivProdArrow ..).symm.trans
      (Equiv.arrowCongr e (.refl _))).bijective
  exact ⟨f, OpenImm.of_isIso _⟩

lemma clock_join [RoofLaw G] [ChartDimAPI G.k] (ι : Type) [Finite ι] :
    ∃ d, Roof (G.line ×ₛ G.meadow ι) d := by
  let f : G.line ⟶ G.meadow Unit := ⟨fun x _ => x, fun _ _ => rfl⟩
  have : IsIso f := by
    rw [Space.isIso_iff_bijective]
    exact fun A => (Equiv.funUnique Unit _).symm.bijective
  obtain ⟨d,r⟩ := RoofLaw.meadow (G := G) (Unit ⊕ ι)
  obtain ⟨_,op⟩ := join G (.refl (Unit ⊕ ι))
  exact ⟨d,(r.openImm op).openImm
    (open_prod (OpenImm.of_isIso f) (OpenImm.of_isIso (𝟙 _)))⟩

lemma runway_join (S : Shape R) (m : ℕ) [NeZero m] :
    ∃ f : runway S m ⟶ R.meadow (S.Full m), OpenImm f := by
  obtain ⟨_,op⟩ := join R.toGround (fullEquiv (S := S) (l := m))
  exact ⟨_,(open_prod (OpenImm.of_isIso (𝟙 _)) loft_open.2).comp op⟩

variable [RoofLaw R.toGround] [ChartDimAPI R.k]

lemma side_roof (S : Shape R) (m : ℕ) [NeZero m] :
    ∃ d, Side S m d := by
  obtain ⟨d,r⟩ := RoofLaw.meadow (G := R.toGround) (S.Full m)
  obtain ⟨_,op⟩ := runway_join S m
  exact ⟨d,r.openImm reed_open.2,r.openImm op⟩

variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}

lemma aisle_roof [NeZero Z.level] (ready : b.Ready) (v : Z.Valid) :
    ∃ d, Aisle b Z d := by
  obtain ⟨d,r⟩ := clock_join R.toGround (S.Full Z.level)
  obtain ⟨_,op⟩ := runway_join S Z.level
  have x : Roof (R.line ×ₛ S.atlas Z.level) d :=
    r.openImm (open_prod (OpenImm.of_isIso (𝟙 _)) reed_open.2)
  have y : Roof (track b Z.level) d :=
    r.openImm (open_prod ready.open_time op)
  obtain ⟨_,_,h,s⟩ := v.charted.atlas
  exact ⟨d,(x.etale h.charted (v.etale h)).desc v.charted h.etale s,
    y.pb v.charted x.chart Z.forget (plan b Z.level) (fun h => v.etale h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
