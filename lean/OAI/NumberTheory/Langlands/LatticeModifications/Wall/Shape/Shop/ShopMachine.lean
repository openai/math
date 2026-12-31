module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.PackFeeAPI.PackFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Paying
public import OAI.NumberTheory.Langlands.LatticeModifications.Tether
import OAI.NumberTheory.Langlands.LatticeModifications.Billing
import OAI.NumberTheory.Langlands.LatticeModifications.Cable.GainFee
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tolerance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shade

/-!
# Adjusted machine

Produce the final packing, with its width bound, tether control
on pairs over a single point, and bill calculation pulled up the
canopy.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop

open _root_.CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Cable canopy
open scoped TensorProduct

variable {R : Roster} {S : Shape R}
  {X : Space R.k} {G : GD X}
  {ℓ : ℕ} {f : X ⟶ S.atlas ℓ} {F : G.Map (S.gd ℓ) f}
  {i : R.I} {a : Option (S.profile i).Aux} {d : (S.profile i).Desk a}
  {m : ℕ} (s : Shop F i d m)
  {A : R.Alg} [PerfectRing A R.p]

private def loom :=
  ((S.harness i d).pull (highMap F)).place (fun j => (s.lane j).pass)

private lemma narrow_loom : s.loom.Narrow (m + S.thickness i + m) :=
  ((S.narrow_harness i d).pull (highMap F)).place fun j => (s.lane j).narrow

private lemma T_loom (D : ℕ) (x : canopy f A) :
    s.loom.T D x = s.voucher D ((down f).app x) ((high f).app x) := by
  rw [loom, T_place_pull_harness]
  exact congrArg ((S.profile i).transcript _ _ _ d) (funext fun j => (s.lane j).T_eq _)

private lemma tether_loom {x y : canopy f A} (h : (down f).app x = (down f).app y) (j) :
    Gauge.Tether ℓ (m + S.thickness i + m : ℕ) ((s.loom.lane j).T x) ((s.loom.lane j).T y) := by
  have t : Gauge.Tether ℓ m ((s.lane j).pass.T x) ((s.lane j).pass.T y) := by
    rw [(s.lane j).T_eq x, h, ← (s.lane j).T_eq]
    exact ((s.lane j).narrow y).tether _
  have e : (S.forget (le_top : (ℓ : ℕ∞) ≤ ⊤)).app ((high f).app x) =
      (S.forget le_top).app ((high f).app y) :=
    x.property.symm.trans ((congrArg _ h).trans y.property)
  rw [Nat.cast_add, Nat.cast_add]
  exact (t.inv.mul (S.tether_lane i e d j)).mul (t.back _ _)

public lemma bounded (D : ℕ) (x : X A) (y : S.atlas ⊤ A)
    (e : f.app x = (S.forget le_top).app y) (j) :
    (s.voucher D x y j).Bounded (D * (m + S.thickness i + m) : ℕ) := by
  have he : s.loom.T D ⟨(x, y), e⟩ = s.voucher D x y := s.T_loom ..
  rw [← he]
  exact (s.loom.lane j).narrow_roll (s.narrow_loom j) D _

variable {D : ℕ} (hσ : R.σ ^ D = 1)
  {n : ℕ} (r : ((S.profile i).spec a).shelf (Fin n))

public def machine (hσ : R.σ ^ D = 1) (r : ((S.profile i).spec a).shelf (Fin n)) :
    Cable R.p (canopyGd F) n Unit 1 D :=
  s.loom.pack D ((S.profile i).wind_pow _ _ D hσ) r

public lemma T_machine (x : canopy f A) :
    (s.machine hσ r).T x = r.pack (s.voucher D ((down f).app x) ((high f).app x)) := by
  rw [machine, Harness.T_pack, T_loom]

public lemma narrow :
    (s.machine hσ r).Narrow (D * (m + S.thickness i + m)) :=
  s.narrow_loom.pack ..

public lemma tether {x y : canopy f A} (h : (down f).app x = (down f).app y) :
    Gauge.Tether ℓ (D * (m + S.thickness i + m) : ℕ)
      ((s.machine hσ r).T x) ((s.machine hσ r).T y) := by
  rw [machine, Harness.T_pack, Harness.T_pack]
  apply r.tether_pack (Int.natCast_nonneg _)
  intro j
  rw [Nat.cast_mul]
  exact Cable.tether_roll _ (s.tether_loom h j) D

@[expose] public def tab (hl : 1 ≤ (ℓ : ℕ∞)) : ℚ ⊗[ℤ] EPic G :=
  EPic.pullQ F (EPic.pullQ (S.forgetMap hl) (S.deskPrice i d)) - 1 ⊗ₜ[ℤ] s.cost

private lemma pullQ_congr {k : Type} [CommRing k]
    {X Y : Space k} {G : GD X} {H : GD Y} {f g : X ⟶ Y}
    (a : G.Map H f) (b : G.Map H g) (h : f = g) (e : a.arr = b.arr) :
    EPic.pullQ a = EPic.pullQ b := by
  subst g
  cases a; cases b; cases e
  rfl

private lemma pullQ_canopy (hl : 1 ≤ (ℓ : ℕ∞)) (q : ℚ ⊗[ℤ] EPic (S.gd 1)) :
    EPic.pullQ (downMap F) (EPic.pullQ F (EPic.pullQ (S.forgetMap hl) q)) =
      EPic.pullQ (highMap F) (EPic.pullQ (S.forgetMap le_top) q) := by
  have w : EPic.pullQ ((downMap F).trans F) =
      EPic.pullQ ((highMap F).trans (S.forgetMap le_top)) :=
    pullQ_congr _ _ (Space.hom_ext fun _ x => x.property) (Space.hom_ext fun _ x => x.property)
  have e : EPic.pullQ ((S.forgetMap le_top).trans (S.forgetMap hl)) =
      EPic.pullQ (S.forgetMap le_top) :=
    pullQ_congr _ _ (Space.hom_ext fun _ _ => S.forget_forget ..)
      (Space.hom_ext fun _ _ => Reframe.Arrow.ext (S.forget_forget ..) (Actor.lower_lower ..))
  rw [← EPic.pullQ_comp, w, EPic.pullQ_comp, ← EPic.pullQ_comp (S.forgetMap _), e]

variable [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
  [RelPicAPI R.p R.k] [BackAPI R.p R.k] [PanelBillAPI R] [PackFeeAPI R.p R.k]

public lemma bill (hD : D ≠ 0) (hl : 1 ≤ (ℓ : ℕ∞)) :
    (s.machine hσ r).bill = EPic.pullQ (downMap F) (s.tab hl) := by
  rw [machine, s.narrow_loom.bill_pack _ _ hD, loom]
  have hn := S.narrow_harness i d
  rw [(hn.pull _).bill_place (fun j => (s.lane j).narrow),
    hn.bill_pull, bill_harness, tab, map_sub, pullQ_canopy, EPic.pullQ_tmul,
    cost, map_sum, TensorProduct.tmul_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => (s.lane j).clerk.sound)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop
