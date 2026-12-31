module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Ignition
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Twine
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Sandwiches on product registers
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

def turn (k : Seat R K) (C N : R.Bundle) (i : IsoA C.gen N.gen) (w : ℝ) :
    k.Ecut C w ≃o k.Ecut N w :=
  ((IsoA.refl _).tensor i).sub.dual

theorem turn_symm (w : ℝ) (x : k.Ecut N w) :
    turn k C N i w (k.isoCut N C i.symm w x) = x := by
  change toDual ((_ ◁ₐ i.hom).push ((_ ◁ₐ i.inv).push x.ofDual)) = x
  rw [← Mor.seq_push]
  change toDual (((tLeft _).map _ ≫ₐ (tLeft _).map _).push x.ofDual) = x
  rw [← AF.map_seq, i.inv_hom, AF.map_aid, Mor.aid_push, toDual_ofDual]

theorem turn_st (w : ℝ) (z : C.Cut) :
    turn k C N i w (k.st C w (toDual z)) =
      k.st N w (toDual (i.hom.push z)) :=
  congrArg toDual ((R.exact_leftG _).sub_push i.hom z).symm

theorem finite_changeCoeff (hi : C.Fits N i) (f : Profile K.G) (x : k.Ink C)
    (hx : k.xi C f x ≠ ⊤) : k.xi N f (k.changeCoeff C N i x) ≠ ⊤ := by
  dsimp only [xi] at *
  have hf : k.ht C (f.mass + 1) (x _) ≠ ⊤ := fun e ↦ hx (by rw [e, EReal.top_sub_coe])
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
  rw [ht, Ne, EReal.neg_eq_top_iff] at hf ⊢
  let e := (Bundle.Fits.refl (k.t.T (f.mass + 1))).tensor hi
  have h := (Bundle.d_ne_bot.mp hf).push _ e.lift.hom
  rw [e.map_lift_hom] at h
  exact Bundle.d_ne_bot.mpr h

theorem drive_changeCoeff [PeelAPI] [Ambient R]
    (g : Stage P D)
    (hi : C.Fits N i) (hn : N.Neutral)
    {f x} (hd : P.Drive C f x) :
    P.Drive N f (k.changeCoeff C N i x) :=
  ⟨hn, hd.regular, g.laws.changeCoeff _ _ i hd.read, finite_changeCoeff hi _ _ hd.finite,
    fun hw he ↦
      (PeelAPI.rules g.laws.toValid g.peeler ((Side.low.mass_nonneg f).trans_lt hw) he).reframe
        (hd.carries hw he) N i⟩

end

section

/-- Sandwich by two cuts. -/
@[expose] public def Band {L : Type*} [Lattice L] (x y l u : L) : Prop :=
  x ⊓ l ≤ y ∧ y ≤ x ⊔ u

theorem turn_band {L M : Type*} [Lattice L] [Lattice M] (f : L ≃o M) (x y l u : L) :
    Band (f x) (f y) (f l) (f u) ↔ Band x y l u := by
  rw [Band, ← f.map_inf, ← f.map_sup, f.le_iff_le, f.le_iff_le, Band]

theorem crop_band {L : Type*} [Lattice L] [IsModularLattice L]
    {x y l u s : L} (hx : x ≤ s) (hy : y ≤ s) :
    Band x y (s ⊓ l) (s ⊓ u) ↔ Band x y l u := by
  rw [Band, ← inf_assoc, inf_eq_left.mpr hx, inf_comm s, ← sup_inf_assoc_of_le _ hx,
    le_inf_iff, and_iff_left hy, Band]

end

variable {B : Alphabet} {U : Twist b B} {V : Twist b (A.prod B)}

@[expose] public def TwinBand (W : Screen S)
    (x : W.Cut A) (y : W.Cut (A.prod B)) (l u : S.Cut B) : Prop :=
  Band (W.push (.left A B) x) y
    (W.st (S.push (.right A B) l)) (W.st (S.push (.right A B) u))

@[expose] public def Couple (T : Twist b A) (U : Twist b B)
    (V : Twist b (A.prod B)) : Prop :=
  (T.bundle.tensor U.bundle).Fits V.bundle (b.r.mulIso A B).bdlGen

def wing (k : Seat R K) (T : Twist b A) (U : Twist b B)
    (w : ℝ) (z : S.Cut B) : k.Ecut (T.bundle.tensor U.bundle) w :=
  k.st _ w (toDual ((tLeft T.bundle.gen).sub (b.trait z)))

namespace Stage

variable (g : Stage P D)
include g

theorem read_band (V : Twist b A)
    (x y : (F.slot X).Cut A) (l u : S.Cut A)
    {w : ℝ} (hw : X.thick.mass < w) :
    Band x y ((F.slot X).st l) ((F.slot X).st u) ↔
    Band (D.read x w) (D.read y w)
      (k.st V.bundle w (toDual (b.trait l))) (k.st V.bundle w (toDual (b.trait u))) := by
  rw [Band, ← g.deck.read_apply_le g.slot hw, ← g.deck.read_apply_le g.slot hw (x := y),
    g.deck.read_inf_apply, g.deck.read_sup_apply, g.deck.read_st hw, g.deck.read_st hw]
  exact crop_band ((g.read_twist V x).le_slot hw) ((g.read_twist V y).le_slot hw)

theorem turn_wing (T : Twist b A) (U : Twist b B) (V : Twist b (A.prod B))
    (w : ℝ) (z : S.Cut B) :
    turn k (T.bundle.tensor U.bundle) V.bundle (b.r.mulIso A B).bdlGen w (wing k T U w z) =
      k.st V.bundle w (toDual (b.trait (S.push (.right A B) z))) := by
  rw [wing, turn_st, g.mount.push, b.r.pass_right, Sb.top_tensor]
  rfl

theorem read_twin (T : Twist b A) (U : Twist b B) (V : Twist b (A.prod B))
    (x : (F.slot X).Cut A) (y : (F.slot X).Cut (A.prod B)) (l u : S.Cut B)
    {w : ℝ} (hw : X.thick.mass < w) :
    TwinBand (F.slot X) x y l u ↔
    Band (k.cylCut T.bundle U.bundle w (D.read x w))
      (k.isoCut V.bundle (T.bundle.tensor U.bundle) (b.r.mulIso A B).bdlGen.symm w (D.read y w))
      (wing k T U w l) (wing k T U w u) := by
  rw [← turn_band (turn k (T.bundle.tensor U.bundle) V.bundle (b.r.mulIso A B).bdlGen w),
    turn_symm, g.turn_wing, g.turn_wing, TwinBand, g.read_band V _ _ _ _ hw, g.deck.read_push,
    k.lace_left]
  rfl

/-- The sandwich principle transferred via a twisted product register. -/
public theorem sandwich [Ambient R] [PeelAPI] (hc : Couple T U V)
    (hn : U.bundle.Neutral)
    {x : (F.slot X).Cut A} {y : (F.slot X).Cut (A.prod B)}
    (hx : Fires P D T x) (hy : Fires P D V y)
    {l u : S.Cut B} (hl : U.bundle.Clear (b.trait l)) (hu : U.bundle.Clear (b.trait u))
    (h : TwinBand (F.slot X) x y l u)
    (hp : Payload K X.thick Y.thick) (t : ℝ) :
    TwinBand (F.slot Y) ((answer D T x Y).ge t) ((answer D V y Y).ge t) l u := by
  have hd := drive_changeCoeff g hc.symm (hx.drive.neutral.tensor hn) hy.drive
  have he := hy.signal.congr hc.symm hd hp hp (.of_forall (fun _ ↦ rfl))
  obtain ⟨w, hw⟩ := exists_gt Y.thick.mass
  rw [g.read_twin T U V _ _ _ _ hw, hx.answers hp t hw, hy.answers hp t hw]
  dsimp only [isoCut]
  dsimp only at he
  rw [he t w hw]
  refine ⟨(hx.signal.sandwich _ hn hd (toDual _) hl hp hp).1 ?_ t w hw,
    (hx.signal.sandwich _ hn hd (toDual _) hu hp hp).2 ?_ t w hw⟩
  · exact (eventually_gt_atTop X.thick.mass).mono
      fun _ e ↦ ((g.read_twin T U V _ _ _ _ e).mp h).1
  · exact (eventually_gt_atTop X.thick.mass).mono
      fun _ e ↦ ((g.read_twin T U V _ _ _ _ e).mp h).2

omit g in
theorem twin_extreme (W : Screen S) (x : W.Cut A) (y : W.Cut (A.prod B)) :
    TwinBand W x y ⊤ ⊥ ↔ W.push (.left A B) x = y := by
  simp [TwinBand, Band, le_antisymm_iff]

public theorem cylinder [Ambient R] [PeelAPI] (hc : Couple T U V)
    (hn : U.bundle.Neutral) (clear : ∀ z, U.bundle.Clear (b.trait z))
    {x : (F.slot X).Cut A}
    (hx : Fires P D T x)
    (hy : Fires P D V ((F.slot X).push (.left A B) x))
    (hp : Payload K X.thick Y.thick) :
    (F.slot Y).run (.left A B) (answer D T x Y) =
      answer D V ((F.slot X).push (.left A B) x) Y :=
  Score2.ext (funext fun t ↦ (twin_extreme ..).mp
    (g.sandwich hc hn hx hy (clear _) (clear _) ((twin_extreme ..).mpr rfl) hp t))

theorem read_gate (T : Twist b A) (e : A.Gate A) (x : (F.slot X).Cut A) (w : ℝ) :
    D.read ((F.slot X).push e.port x) w =
      k.isoCut T.bundle T.bundle (b.r.iso e).bdlGen w (D.read x w) := by
  rw [g.deck.read_push, k.lace_gate]
  rfl

public theorem answer_gate (e : A.Gate A) (he : T.bundle.Fits T.bundle (b.r.iso e).bdlGen)
    {x : (F.slot X).Cut A} (hx : Fires P D T x)
    (h : (F.slot X).push e.port x = x)
    (hp : Payload K X.thick Y.thick) (t : ℝ) :
    (F.slot Y).push e.port ((answer D T x Y).ge t) =
      (answer D T x Y).ge t := by
  obtain ⟨w, hw⟩ := exists_gt Y.thick.mass
  rw [← g.deck.read_apply_inj g.slot hw, g.read_gate T, hx.answers hp t hw]
  exact hx.signal.congr he hx.drive hp hp (.of_forall fun w ↦
    (g.read_gate T e x w).symm.trans (by rw [h])) t w hw

end Stage
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
