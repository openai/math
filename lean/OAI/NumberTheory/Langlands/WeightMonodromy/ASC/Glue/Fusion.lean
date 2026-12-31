module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Sandwich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Twine

/-!
# Tensor degree with twists
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

open scoped Ac

section

variable {C N : R.Bundle} {i : IsoA C.gen N.gen}

theorem fits_degree (h : C.Fits N i) (x : C.Cut) : N.d (i.hom.push x) = C.d x := by
  rw [← h.map_lift_hom]
  exact C.d_push N (C.satMono_of_isIso N h.lift.hom_isIso) _

theorem fits_assoc (C N M : R.Bundle) :
    ((C.tensor N).tensor M).Fits (C.tensor (N.tensor M)) (tAssoc _ _ _) :=
  ⟨⟨_, C.map_tAssoc_hom N M⟩, ⟨_, C.map_tAssoc_inv N M⟩⟩

theorem le_d_cyl (hn : N.Neutral) (hr : N.rank = 1) (x : C.Cut) :
    C.d x ≤ (C.tensor N).d (x.tensor ⊤) := by
  rcases eq_or_ne (C.d x) ⊥ with h|h
  · exact h.le.trans bot_le
  have e : R.rank (⊤ : N.Cut).obj = 1 := (Sb.rk_top N.gen).trans hr
  rw [Bundle.d_tensor (Bundle.d_ne_bot.mp h) (N.rational_top), Bundle.d_top,
    hn.deg, e, EReal.coe_zero, EReal.coe_one, mul_one, zero_mul, add_zero]

theorem clear_tensor {x : C.Cut} {y : N.Cut} (hx : C.Clear x) (hy : N.Clear y) :
    (C.tensor N).Clear (x.tensor y) := by
  unfold Bundle.Clear at *
  rw [Bundle.d_tensor (Bundle.d_ne_bot.mp (by rw [hx]; simp))
    (Bundle.d_ne_bot.mp (by rw [hy]; simp)), hx, hy, zero_mul, zero_mul, zero_add]

end

variable {B C : Alphabet} {U : Twist b B} {V : Twist b (A.prod B)}

public theorem Couple.clear_left (hc : Couple T U V) (hb : b.Valid)
    (hn : U.bundle.Neutral) {d : S.Cut A} (hd : T.bundle.Clear (b.trait d)) :
    V.bundle.Clear (b.trait (S.push (.left A B) d)) := by
  rw [Bundle.Clear, hb.push, b.r.pass_left, fits_degree hc]
  exact clear_tensor hd (by rw [Bundle.Clear, Bundle.d_top, hn.deg, EReal.coe_zero])

public theorem Stage.ht_left (g : Stage P D) (hc : Couple T U V) (hn : U.bundle.Neutral)
    (x : (F.slot X).Cut A) (w : ℝ) :
    k.ht V.bundle w (D.read ((F.slot X).push (.left A B) x) w) ≤
      k.ht T.bundle w (D.read x w) := by
  rw [g.deck.read_push, k.lace_left, Seat.ht, Seat.ht, EReal.neg_le_neg_iff]
  let M := k.t.T w
  have e := ((Bundle.Fits.refl M).tensor hc)
  change _ ≤ (M.tensor V.bundle).d
    ((_ ◁ₐ (b.r.mulIso A B).bdlGen.hom).push
      ((tAssoc _ _ _).hom.push ((tRight U.bundle.gen).sub (D.read x w).ofDual)))
  rw [← Sb.tensor_top]
  exact ((le_d_cyl hn (rank_bundle U) _).trans_eq (fits_degree (fits_assoc M _ _) _).symm).trans_eq
    (fits_degree e _).symm

variable (r : Regs finiteKit.groupoid R) (A B C : Alphabet)

theorem assoc :
    ((r.mulIso A B).bdlGen.hom ▷ₐ (r.tile C).gen) ≫ₐ
      (r.mulIso _ _).bdlGen.hom ≫ₐ
        (r.iso (Lab.Gate.assoc A B C)).bdlGen.hom =
    (tAssoc _ _ _).hom ≫ₐ
      (_ ◁ₐ (r.mulIso B C).bdlGen.hom) ≫ₐ
        (r.mulIso _ _).bdlGen.hom := by
  have e :
      ((r.mulIso A B).bdlObj.hom ▷ₐ (r.tile C).obj) ≫ₐ
        (r.mulIso (A.prod B) C).bdlObj.hom ≫ₐ
          (r.iso (Lab.Gate.assoc A B C)).bdlObj.hom =
      (tAssoc (r.tile A).obj (r.tile B).obj (r.tile C).obj).hom ≫ₐ
        ((r.tile A).obj ◁ₐ (r.mulIso B C).bdlObj.hom) ≫ₐ
          (r.mulIso A (B.prod C)).bdlObj.hom :=
    congrArg (fun z : _root_.OAI.NumberTheory.Langlands.Row.Iso _ _ ↦ z.bdlObj.hom) (r.assoc A B C)
  let M := ((r.tile A).tensor (r.tile B)).tensor (r.tile C)
  have h := congrArg (M.map (r.tile _)) e
  rw [M.map_seq ((r.tile (A.prod B)).tensor (r.tile C)) _,
    Bundle.map_seq _ (r.tile _) _, Bundle.map_tensor, Bundle.map_aid] at h
  rw [M.map_seq ((r.tile A).tensor ((r.tile B).tensor (r.tile C))) _,
    Bundle.map_tAssoc_hom,
    Bundle.map_seq _ ((r.tile A).tensor (r.tile (B.prod C))) _,
    Bundle.map_tensor, Bundle.map_aid] at h
  exact h

private theorem cross_clear {P Q Y : R.Bundle} {Z : R.G} (i : IsoA P.gen Q.gen)
    (j : IsoA P.gen Y.gen) (v : IsoA Q.gen Z) (w : IsoA Y.gen Z)
    (hi : P.Fits Q i) (hj : P.Fits Y j)
    (h : i.hom ≫ₐ v.hom = j.hom ≫ₐ w.hom)
    {x : Q.Cut} {y : Y.Cut}
    (hp : v.hom.push x = w.hom.push y) (hy : Y.Clear y) : Q.Clear x := by
  have e : x = (j.symm.trans i).hom.push y := by
    apply v.hom_monic.push_injective
    rw [← Mor.seq_push]
    change _ = ((j.inv ≫ₐ i.hom) ≫ₐ _).push y
    rw [Mor.seq_assoc, h, j.inv_hom_seq, hp]
  rw [Bundle.Clear, e, fits_degree (hj.symm.trans hi)]
  exact hy

theorem fits_mul :
    ((r.tile A).tensor (r.tile B)).Fits (r.tile (A.prod B)) (r.mulIso A B).bdlGen :=
  Bundle.fits_mapIso _ _ (r.mulIso A B).bdlObj

/-- Clarity on the complementary alphabet to the twisted factor. -/
public theorem clear_dry
    {A B C : Alphabet} {T : Twist b A} {U : Twist b (A.prod B)}
    {V : Twist b ((A.prod B).prod C)}
    (hb : b.Valid) (hn : T.bundle.Neutral)
    (hu : (T.bundle.tensor (b.r.tile B)).Fits U.bundle (b.r.mulIso A B).bdlGen)
    (hv : (U.bundle.tensor (b.r.tile C)).Fits V.bundle (b.r.mulIso (A.prod B) C).bdlGen)
    (d : S.Cut (B.prod C)) :
    V.bundle.Clear (b.trait (S.push ((Port.right A B).prod (.refl C)) d)) := by
  have hi := (hu.tensor (Bundle.Fits.refl (b.r.tile C))).trans hv
  have hj := (fits_assoc _ _ _).trans ((Bundle.Fits.refl T.bundle).tensor (fits_mul b.r B C))
  have hc := clear_tensor (x := (⊤ : T.bundle.Cut))
    (by rw [Bundle.Clear, Bundle.d_top, hn.deg, EReal.coe_zero]) (hb.clear d)
  refine cross_clear (Q := V.bundle) (Y := T.bundle.tensor (b.r.tile (B.prod C)))
    _ _ (b.r.iso (Lab.Gate.assoc A B C)).bdlGen
    (b.r.mulIso A (B.prod C)).bdlGen hi hj ?_ ?_ hc
  · have h := assoc b.r A B C
    rw [← Mor.seq_assoc, ← Mor.seq_assoc (tAssoc _ _ _).hom] at h
    exact h
  · rw [hb.push, ← b.r.pass_gate, ← b.r.pass_trans, ← b.r.pass_right]
    rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
