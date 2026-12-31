module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Stretch

/-!
# Ticket prices after forgetting equivariance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space Lintel Wall

namespace Lintel
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma strip_cls' (L : ELine G) : strip _ (EPicR.cls L) = issue L.val :=
  strip_cls _

lemma strip_pull' {f : X ⟶ Y} (F : GD.Map G H f) (x : EPicR H) :
    strip _ (EPicR.pull F x) = send f (strip _ x) :=
  strip_pull F x

lemma issue_dual' (L : QC.Line X) : issue L.dual = -issue L :=
  map_neg _ L.cls

end Lintel

variable {R : Roster} {S : Shape R} {O : Layer S}

namespace Wall

lemma Special.strip_hrz (X : Special O) (p) : strip _ (X.hrz p) = 0 := by
  by_cases h : (1 : ℕ∞) ≤ O.level
  · rw [X.hrz_signed_formula h, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, strip_cls']
    change _ • RealCoeff.of 0 = _
    rw [map_zero, smul_zero]
  · rw [Special.hrz, dite_eq_right h, LinearMap.zero_apply, map_zero]

lemma Farm.strip_hrz (M : Farm O) (p) : strip _ (M.hrz p) = 0 :=
  M.special.strip_hrz p

namespace Fan.Wrap
variable {f : Fan S} (w : f.Wrap) (O) (h : (1 : ℕ∞) ≤ O.level)

lemma strip_ellY (i) :
    strip _ (w.ellY O h i) =
      send ((w.yachtModel O h).spIncl ≫ w.yachtView O h) (issue (f.yachtEll i)) := by
  rw [ellY, map_neg, strip_pull', strip_cls', send_comp,
    yachtEll, issue_dual', map_neg, map_neg, send_issue (w.yachtView O h)]
  rfl

lemma strip_xiY :
    strip _ (w.xiY O h) =
      send ((w.yachtModel O h).spIncl ≫ w.yachtView O h)
        (f.unitSlope • issue f.yachtLine) := by
  rw [xiY, map_smul, strip_pull', strip_cls', map_smul, send_comp, send_issue (w.yachtView O h)]
  rfl

lemma strip_billY (p g j) :
    strip _ (w.billY O h p g j) =
      send ((w.yachtModel O h).spIncl ≫ w.yachtView O h)
        ((j * f.unitSlope) • issue f.yachtLine - ∑ i, g i • issue (f.yachtEll i)) := by
  rw [billY, map_add, map_sub, Special.strip_hrz, sub_add_eq_add_sub, zero_add, map_sub]
  refine congrArg₂ (·-·) ?_ ?_
  · rw [map_smul, strip_xiY, mul_smul, map_smul _ j]
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, strip_ellY, map_smul]

end Fan.Wrap
end Wall

namespace Canteen.Ticket

lemma plain_horizontal {X : Farm O} (t : Ticket X) (p)
    (ht : t.net = X.hrz p - X.cl t.fee) :
    t.plain = 0 := by
  rw [plain, ht, sub_add_cancel]
  exact X.strip_hrz _

lemma plain_billY {f : Fan S} {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level}
    {X : Model O 0} (t : Ticket X.farm) (a : X.Hoist (w.yachtModel O h)) (p g j)
    (ht : t.net + X.farm.cl t.fee = EPicR.pull a.special.gdMap (w.billY O h p g j)) :
    t.plain = send (X.spIncl ≫ a.map ≫ w.yachtView O h)
      ((j * f.unitSlope) • issue f.yachtLine - ∑ i, g i • issue (f.yachtEll i)) := by
  rw [plain, ht]
  exact (strip_pull' ..).trans ((congrArg _ (w.strip_billY ..)).trans (send_comp ..).symm)

end Canteen.Ticket
end OAI.NumberTheory.Langlands.LatticeModifications
