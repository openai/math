module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Valuation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Receipts
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem

open ArithmeticGeometry.Langlands

/-!
# Arithmetic reads of marker helices

Through a flat deck and a projection, a display computes exactly
a wound cut (at each breadth strictly larger than the deck).
-/

open Rim Winding _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Valuation ArithmeticIntersections Arith OrderDual Filter

namespace Cross

variable {K : Sky} {R : Arith} {S : Static} {H : GField} {L : ℝ}

private theorem slot_congr (k : Seat R K) (Y : R.Bundle) (w : ℝ)
    {f g : Profile K.G} (h : f.toFun =ᵐ[K.κ] g.toFun) :
    k.slot Y w f = k.slot Y w g := by
  have m (a : Profile K.G) : (a - f).mass = (a - g).mass := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [h] with z hz
    rw [Profile.sub_apply, Profile.sub_apply, hz]
  unfold Seat.slot Tape.Label.kernel Tape.Label.slotK Tape.Label.candidate
  simp_rw [m]

private theorem sight_eq_form (s : Side) (f : Profile K.G) :
    sight s f = s.form f := by cases s <;> rfl

variable {k : Seat R K} {b : MountOp S R} {F : Surface K S} {s : Side}
  {D : SideDeck k b F s} (hd : D.Good) (hf : F.SlotLaw)

variable {π : K.G →ₜ* H.G} {A : Alphabet} {X : Shape K}
  {C : Set H.G} {I : FBand L} {a κ w : ℝ}

private theorem slot_flat (h : Flat X s π C I a) :
    k.slot (b.r.tile A) w (s.form X.thick) =
      k.slot (b.r.tile A) w ((Profile.colored I.lo I.hi C a).pull π) := by
  apply slot_congr
  rw [← sight_eq_form]
  exact h

include hd hf in
private theorem read_slice (hw : s.mass X.thick < w)
    {Y : Shape K} (p : Y.Starts X) (h : Flat Y s π C I a) (z : S.Cut A) :
    D.read (F.into p ⊤ ⊓ (F.slot X).st z) w =
      k.slot (b.r.tile A) w ((Profile.colored I.lo I.hi C a).pull π) ⊓
      k.st (b.r.tile A) w (toDual (b.trait z)) := by
  have bw : (s.form X.thick).mass < w := by rwa [Side.mass_form]
  have nw : (s.form Y.thick).mass < w := by
    rw [Side.mass_form]
    exact (s.mass_mono p).trans_lt hw
  rw [← hf.into_crop, Beam.cut_st, hd.read_into p bw, hd.read_st nw,
    Seat.draw, slot_flat h]

variable {E : Base} (r : Reversal E.R R)
  {U : E.R.Bundle} (n : Mirror r U (b.r.tile A))

include hd in
theorem read_total (h : Flat X s π C I a) (hw : s.mass X.thick < w) :
    D.read (⊤ : (F.slot X).Cut A) w =
      relay r k π w n
        ((Sb.pair _ _).left ((back r k π w).slot (Profile.colored I.lo I.hi C a))) := by
  rw [hd.read_top, slot_flat h, relay_left]
  rwa [Side.mass_form]

variable [R.Coherent] [E.R.Coherent]
  {x : (F.slot X).Flag A} {M : H.G → S.Flag A}
  (N : H.G → Score2 U.Cut)

include hd hf in
theorem read_strike (align : ∀ β ∈ C, ∀ t, n.cut ((N β).ge t) = toDual (b.trait ((M β).ge t)))
    (hx : Displays F s π C M x) (h : Flat X s π C I a) (hw : s.mass X.thick < w)
    (hk : 0 < κ) (z : ℝ) :
    D.read ((helix F x κ).ge z) w =
      relay r k π w n (wind (back r k π w).bundle U (back r k π w).slot I C N a κ z) := by
  rw [hx.expansion hf h hk z, hd.read_iSup hf, iSup_apply,
    wind, iSup_subtype', OrderIso.map_iSup]
  refine iSup_congr fun β => ?_
  rw [hd.read_iSup hf, iSup_apply, piece, IndepPair.wound, OrderIso.map_iSup]
  refine iSup_congr fun t => ?_
  rw [IndepPair.rect, map_inf (relay r k π w n), relay_left, relay_right, align _ β.prop]
  exact read_slice hd hf hw _ ((h.grain_flat β.prop).head_flat _) _

/-- Arithmetic price of a full cylinder is the scalar wire price. -/
def Baseline (R : Arith) : Prop :=
  ∀ {X Y : R.Bundle}, X.Neutral → Y.Neutral → Y.rank = 1 → ∀ x : X.Cut,
    (X.tensor Y).d ((Sb.pair X.gen Y.gen).left x) = X.d x

/- Costing conclusion CostBound for each broad width gives all receipts. -/
include hd hf in
theorem receipts [NeutralTensor E.R]
    (base : Baseline E.R)
    (hU : U.Neutral) (hr : U.rank = 1)
    (align : ∀ β ∈ C, ∀ t, n.cut ((N β).ge t) = toDual (b.trait ((M β).ge t)))
    (hx : Displays F s π C M x) (hX : X.Regular)
    (h : Flat X s π C I a) (hk : 0 < κ) {q c : ℝ}
    (rate : ∀ w, s.mass X.thick < w →
      (back r k π w).bundle.Neutral ∧
      CostBound (back r k π w).bundle U (back r k π w).slot I C N a κ w 1 q c) :
    Receipts F s (helix F x κ) (budget I a κ q c) := by
  intro w hw
  obtain ⟨hwarm, cost⟩ := rate w hw
  have g := cost.winding
  rw [mul_one] at g
  have pw (x' : (F.slot X).Cut A) :
      price F s w x' = k.ht (b.r.tile A) w (D.read x' w) :=
    (hd.ht_read hX (by rwa [Side.mass_form]) _).symm
  refine ⟨_,_,g,?_,fun z => ?_⟩
  · rw [pw, read_total hd r n h hw, relay_ht r k π w n hwarm hU,
      base hwarm hU hr, hwarm.coe_height]
  · rw [pw, read_strike hd hf r n N align hx h hw hk,
      relay_ht r k π w n hwarm hU, (hwarm.tensor hU).coe_height]

end Cross

variable {K : Sky} {R : Arith} {S : Static} {H : GField}
  {k : Seat R K} {b : MountOp S R} {F : Surface K S}

variable {E : Base} [E.R.Coherent]

/-- Passive alignment of static microphone with arithmetic markers. -/
structure Resonant (r : Reversal E.R R) (b : MountOp S R) (N : Markers E.R)
    (m : Mic S) where
  passive (A) : Mirror r (N.bundle A) (b.r.tile A)
  tone {A B} (x : EN.Piece A B) (t : ℝ) :
    (passive A).cut ((N.mark x).ge t) = toDual (b.trait ((m.mark x).ge t))
  neutral (A) : (N.bundle A).Neutral

theorem resonance [R.Coherent] [NeutralTensor E.R]
    (base : Cross.Baseline E.R)
    {D : Deck k b F} (hd : D.Good) (hf : F.SlotLaw)
    {r : Reversal E.R R} {N : Markers E.R} {m : Mic S}
    (mu : Resonant r b N m) {π : K.G →ₜ* H.G} (hp : Function.Surjective π)
    (warm : ∀ w, 0 < w → GoodWire E H (back r k π w) w)
    (rank : ∀ w, 0 < w → (k.t.T w).rank = w)
    {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : ZpMatRep p (AbsGal ℚ) ι} {G : GField} {c}
    (hc : WindCost E N ρ G c) :
    Law F m ρ G π c := by
  constructor
  intro s X hX C hC L I hI a ha flat n hn A B f hA hB hcard hread x hx κ T hk hT
  let mir := mu.passive A.lab
  have rk : (N.bundle A.lab).rank = 1 := mir.rank.trans (b.r.rank_tile A.lab)
  refine hx.pay hf hp flat hk (Cross.receipts (hd s) hf r mir (fun β => N.mark (f β))
    base (mu.neutral _) rk (fun β _ => mu.tone (f β)) hx hX flat hk ?_) hT
  intro w hw
  have pos := (s.mass_nonneg X.thick).trans_lt hw
  have hot := warm w pos
  have wt : (back r k π w).bundle.rank / w = 1 := by
    have eq : (back r k π w).bundle.rank = w :=
      (r.symm.rank_bundle _).trans (rank _ pos)
    rw [eq, div_self pos.ne']
  have bill := hc.bound n hn hot hC A B f hA hB hcard hread I hI ha
    ((flat.meters hp).1.symm.trans_lt hw) hk
  rw [wt] at bill
  obtain ⟨_,g,_⟩ := hot
  exact ⟨g.neutral,bill⟩

end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
