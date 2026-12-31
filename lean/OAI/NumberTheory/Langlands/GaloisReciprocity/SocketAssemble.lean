module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket.Cut.Prefix
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Edge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket.Modular
import OAI.NumberTheory.Langlands.GaloisReciprocity.Dummy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Assembling the surface

Proof of SocketAPI (both versions).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections _root_.MeasureTheory OrderDual
open scoped NNReal

namespace Socket

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {V : Socket k b}

open Arith

/-- Input: weaving a port preserves degree on register products. -/
@[expose] public def WeaveDegrees : Prop :=
  ∀ {R : Arith} [Ambient R] [Full R] [Trimmed R]
    (r : Regs finiteKit.groupoid R) (X : R.Bundle), X.Neutral →
    ∀ {A B : Alphabet} (p : Port A B) (x : (X.tensor (r.tile A)).Cut),
      (X.tensor (r.tile B)).d (r.weave X p x) = (X.tensor (r.tile A)).d x

namespace Cut

variable {h : Context V} {X Y : Shape K} {A B C : Alphabet} {w : ℝ}

/-! ### Slot fee -/

def xi (x : Cut h X A) := k.xi (b.r.tile A) X.thick x.ink

theorem ht_eq (hX : X.Regular) (hw : X.thick.mass < w) (x : Cut h X A) :
    k.ht (b.r.tile A) w (x.ink w) = xi x + ↑(w * x.occ.moment : ℝ) :=
  h.hk.affine _ (b.r.neutral A) hX x.read hw

theorem xi_into (hY : Y.Regular) (m : Y.Starts X) (y : Cut h Y A) :
    xi (into m y) = xi y := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  exact (h.hk.xi_congr (into m y).read (h.hk.read_widen m y.read) hw
    (ink_into m hw y)).trans (h.hk.xi_widen (b.r.neutral _) hY m y.read)

def price (x : Cut h X A) :=
  xi x + ↑(X.otherMass * X.side.mass x.occ : ℝ)

theorem price_nonneg [NeutralTensor R] (hX : X.Regular) (x : Cut h X A) : 0 ≤ price x := by
  cases X with
  | mk s f => cases s with
    | low => exact h.ok.fee hX x.mem
    | high => exact h.hk.edge_nonneg (b.r.neutral _) hX x.read

theorem price_st (h : Context V) (hX : X.Regular) (d : S.Cut A) :
    price (st h X d) = ↑(rk d * X.energy : ℝ) := by
  obtain ⟨_, hw⟩ := exists_gt X.thick.mass
  have e := h.hk.xi_congr (st h X d).read (h.hk.draw ..) hw (ink_st h hw d)
  rw [price, xi, e, h.hk.xi_draw (X := toDual (b.trait d)) (b.r.tile A) (b.r.neutral _)
      hX (h.hb.clear d),
    Seat.rk_trait_dual h.hb, mass_occ_st, ← EReal.coe_add]
  congr 1
  unfold Shape.otherMass Shape.energy
  cases X.side <;> simp <;> ring

theorem price_push [Ambient R] [Full R] [Trimmed R] (hw : WeaveDegrees)
    (p : Port A B) (x : Cut h X A) : price (push p x) = price x := by
  have nh := h.hk.phase.tape.neutral ((Side.low.mass_nonneg X.thick).trans (lt_add_one _).le)
  have he : (k.occ _ _ (push p x).ink).moment = (k.occ _ _ x.ink).moment :=
    Side.high.mass_congr (occ_push p x)
  rw [price, price, X.side.mass_congr (occ_push p x), xi, xi,
    Seat.xi, Seat.xi, he, ink_push, Seat.ht, Seat.ht, Seat.laceAt, ofDual_toDual,
    hw b.r (k.t.T (X.thick.mass + 1)) nh]

private theorem price_algebra {u d : EReal} {a b : ℝ} (he : -d = u + ↑a) :
    -(u + ↑b) = d + ↑(a - b) := by
  rw [← neg_neg d, he, EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    EReal.coe_sub, sub_eq_add_neg _ (a : EReal), add_assoc, sub_eq_add_neg (a : EReal),
    ← add_assoc (-(a : EReal)), ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
    zero_add]
  rfl

theorem degree [Compatible R] (h : Context V) (hX : X.Regular) (A : Alphabet) :
    ∃ D : Degree (Cut h X A), ∀ x, D x = -price x := by
  obtain ⟨w, hw⟩ := exists_gt X.thick.mass
  let m (s : Side) (x : Cut h X A) := s.mass x.occ
  apply exists_degree (D := (k.ET (b.r.tile A) w).degree) (f := fun x ↦ (x.ink w).ofDual)
    (r := fun x ↦ w * m .high x - X.otherMass * m X.side x)
  · change -price (st h X (⊥ : S.Cut A)) = 0
    rw [price_st h hX, rk_bot, zero_mul, EReal.coe_zero, neg_zero]
  · change -price (st h X (⊤ : S.Cut A)) ≠ ⊥
    rw [price_st h hX, ← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  · exact fun x ↦ (EReal.neg_le_neg_iff.mpr (price_nonneg hX x)).trans (by simp)
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  · have hm (s : Side) (x y : Cut h X A) :
        m s (x ⊔ y) + m s (x ⊓ y) = m s x + m s y := (meter h X A).mass_mod s x y
    intro x y
    rw [← add_sub_add_comm, ← add_sub_add_comm]
    simp only [← mul_add, hm]
  · exact continuous_ofDual.comp (embedding_ink hw).uniformContinuous.continuous
  · have hc (s) : Continuous (m s) := (meter h X A).continuous_mass s
    exact ((hc _).const_mul _).sub ((hc _).const_mul _)
  · intro x
    exact price_algebra (ht_eq hX hw x)

theorem fee [Ambient R] [Full R] [Trimmed R] (hw : WeaveDegrees)
    (h : Context V) (X : Shape K) :
    ∃ fee : Fee (screen h X), X.Regular →
      fee.total = X.energy ∧ ∀ {A} (x : Cut h X A), fee.bill x = price x := by
  by_cases hX : X.Regular
  · choose D e using degree h hX
    have he (A) (x) : -D A x = price x := by rw [e, neg_neg]
    let fee : Fee (screen h X) :=
      { total := X.energy
        degree := D
        nonpos := by
          intro A x
          exact EReal.neg_nonneg.mp ((he A x).symm ▸ price_nonneg hX x)
        degree_push := by
          intro A B p x
          change D B (push p x) = D A x
          rw [e, e, price_push hw]
        static := by
          intro A d
          exact (he A (st h X d)).trans (price_st h hX d) }
    exact ⟨fee, fun _ ↦ ⟨rfl, fun {_} ↦ he _⟩⟩
  · exact ⟨Fee.free _, fun hm ↦ (hX hm).elim⟩

/-! ### Single deck -/

theorem assemble [Ambient R] [Full R] [Trimmed R] (hw : WeaveDegrees)
    (h : Context V) (ha : K.BasicEnergy) :
    ∃ F : Surface K S, ∃ D : LowDeck k b F, F.SlotLaw ∧ D.Good ∧ V.Realized D := by
  choose p hp using fee hw h
  let F : Surface K S := {
    board := S.screen
    cost _ := .free _
    slot := screen h
    fee := p
    reduce X := (screen h X).display
    occ := occ
    crop m := beam m
    into m := into m
    lens _ _ _ := .empty _ _
    resp _ := Score2.constant 0 }
  have xi_eq {X : Shape K} (hX : X.Regular) {A} (x : (F.slot X).Cut A) :
      F.xi x = xi x := by
    change (p X).bill x - ↑(X.otherMass * F.len x : ℝ) = _
    have e : F.len x = X.side.mass (occ x) := mass_mul_rk x
    rw [e, (hp _ hX).2, price, EReal.add_sub_cancel_right]
  refine ⟨F, ⟨ink⟩, ?_, ?_, ?_⟩
  · exact {
      board_rank := S.rank_eq
      board_indep := S.indep
      cost_total _ := rfl
      slot_rank := rank_one
      fee_total hX := (hp _ hX).1
      regular_join _ _ _ _ hr := ha.regular_sum (fun i _ ↦ hr i)
      crop_refl := beam_refl h
      crop_trans := beam_trans h
      into_le m _ x y := adj m x y
      crop_into m _ x := crop_into m x
      into_crop m _ x := into_crop m x
      into_push m _ _ p x := into_push m p x
      crop_reduce m := Beam.ext (fun x ↦ crop_st m x)
      xi_into m hy hx _ x := by rw [xi_eq hx, xi_eq hy]; exact xi_into hy m x
      res_exact := mask_exact
      split m := split h m
      len_eq := mass_mul_rk
      occ_mono := occ_mono
      occ_mod := occ_mod
      occ_reduce X _ x := occ_st h X x
      occ_indep_reduce := occ_indep
      occ_into m _ x := occ_into m x
      occ_crop m _ x := occ_crop m x
      occ_push := occ_push
      rk_reduce X _ x := rk_st h X x
      charges_reduce _ xs _ _ :=
        Fee.free_charges_display (fun i ↦ screen h (xs i)) _ }
  · exact {
      regular e := e
      normal := normal
      read_bot := ink_bot (h := h)
      read_top := ink_top (h := h)
      read_inf _ _ := rfl
      read_sup _ _ := rfl
      read_st e _ x := ink_st h e x
      read_push _ _ := rfl
      read_into m _ e _ y := ink_into m e y
      occ_read _ := Filter.EventuallyEq.rfl
      xi_read hx _ x := (xi_eq hx x).symm
      rk_read e _ x := rk_ink e x
      ht_read hx _ e _ x := by rw [xi_eq hx]; exact ht_eq hx e x }
  · intro X A x
    exact ⟨fun e ↦ ⟨⟨_, e⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact mem y⟩

end Cut
end Socket

/-! ### Decks on both sides -/

open Arith

namespace Duplex

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {V : Duplex k b} (hk : k.Laws) (h : V.OK)
include hk h

/-- Projection. The fee inequality here is the edge-width inequality on the high side. -/
theorem ok_low [NeutralTensor R] (hd : ∀ f, K.Regular f → K.Regular f.dual) :
    V.low.OK where
  normal := by rintro f A x ⟨_, he⟩; exact h.normal_low he
  draw f _ d := ⟨_, h.draw f d⟩
  inf := by rintro f A x y ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, h.inf hx hy⟩
  sup := by rintro f A x y ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, h.sup hx hy⟩
  lace p := by rintro x ⟨_, he⟩; exact ⟨_, h.lace p he⟩
  into m := by rintro A x ⟨_, he⟩; exact ⟨_, h.into m he⟩
  crop m := by rintro A x ⟨_, he⟩; exact ⟨_, h.crop m he⟩
  closed := h.closed
  fee := by
    rintro f hf A x ⟨y, he⟩
    have hn := hk.edge_nonneg (b.r.neutral A) (hd _ hf) (h.normal_high he).read
    have em : (k.occ (b.r.tile A) f.dual y).moment = (k.occ (b.r.tile A) f x).mass :=
      (Side.high.mass_congr (h.occ he)).trans (Side.high.moment_form _)
    rw [Seat.edge, h.xi hf he, em] at hn
    rw [← show f.dual.mass = f.moment from Side.high.mass_form f]
    exact hn

/-- Partial function by intersections and ranks. -/
theorem unique {f A x y z} (e : V.pair f A x y) (e' : V.pair f A x z) : y = z := by
  obtain ⟨_, hw⟩ := exists_gt f.dual.mass
  have u {y z} (a : V.pair f A x y) (b : V.pair f A x z) (hle : y ≤ z) : y = z := by
    apply (hk.normal_eq (h.normal_high a) (h.normal_high b) hw).mp
    apply eq_of_le_of_rk_ge (hle _)
    rw [hk.rk_read (h.normal_high a).read hw, hk.rk_read (h.normal_high b).read hw]
    exact (Side.low.mass_congr ((h.occ a).trans (h.occ b).symm)).ge
  have i := h.inf e e'
  rw [inf_idem] at i
  exact (u i e inf_le_left).symm.trans (u i e' inf_le_right)

omit h in
theorem eq_resize {C f x y} (hx : k.Normal C f x) (hy : k.Read C f y)
    (he : ∀ w, f.mass < w → x w = y w) : x = k.resize C f y := by
  obtain ⟨_, hw⟩ := exists_gt f.mass
  apply (hk.normal_eq hx (hk.resize _ hy) hw).mp
  rw [he _ hw, hk.resize_eq _ hy (max_lt hw hw)]

variable {F : Surface K S} {L : LowDeck k b F} {H : SideDeck k b F .high}

theorem high_good (hb : b.Valid) (hd : ∀ f, K.Regular f → K.Regular f.dual)
    (hl : L.Good)
    (pair : ∀ {X A} (x : (F.slot X).Cut A), V.pair X.thick A (L.read x) (H.read x)) :
    H.Good := by
  have hr {X : Shape K} (e : X.Regular) : K.Regular (Side.high.form X.thick) := hd _ e
  have u {X A} (x : (F.slot X).Cut A) {y} (e : V.pair X.thick A (L.read x) y) :
      H.read x = y := unique hk h (pair x) e
  have hn {X A} (x : (F.slot X).Cut A) :
      k.Normal (b.r.tile A) (Side.high.form X.thick) (H.read x) :=
    h.normal_high (pair x)
  have ho {X A} (x : (F.slot X).Cut A) :
      k.occ (b.r.tile A) (Side.high.form X.thick) (H.read x) =ᵐ[K.κ] Side.high.form (F.occ x) :=
    (h.occ (pair x)).trans ((Side.high.form_ae_eq ..).mpr (hl.occ_read x))
  have hxi {X : Shape K} (e : X.Regular) {A} (x : (F.slot X).Cut A) :
      k.xi (b.r.tile A) (Side.high.form X.thick) (H.read x) = F.xi x :=
    (h.xi e (pair x)).trans (hl.xi_read e x)
  have hs {X : Shape K} {w} (hw : (Side.high.form X.thick).mass < w) {A} (d : S.Cut A) :
      H.read ((F.slot X).st d) w =
        k.draw (b.r.tile A) (Side.high.form X.thick) (toDual (b.trait d)) w := by
    rw [← hk.resize_eq _ (hk.draw ..) (max_lt hw hw)]
    apply congrFun
    apply u
    rw [eq_resize hk (hl.normal _) (hk.draw ..) (fun _ hw ↦ hl.read_st hw _)]
    exact h.draw _ _
  refine {
    regular := hr
    normal := hn
    occ_read := ho
    xi_read := hxi
    read_st := hs
    read_inf x y := u _ (by rw [hl.read_inf]; exact h.inf (pair x) (pair y))
    read_sup x y := u _ (by rw [hl.read_sup]; exact h.sup (pair x) (pair y))
    read_push p x := u _ (by rw [hl.read_push]; exact h.lace p (pair x))
    read_bot := ?_
    read_top := ?_
    read_into := ?_
    rk_read := ?_
    ht_read := ?_ }
  · intro X A
    funext w
    rcases lt_or_ge (Side.high.form X.thick).mass w with hw | hw
    · rw [← (F.slot X).st_bot, hs hw, Seat.draw, hb.bot, Seat.st, ofDual_toDual,
        AF.sub_top, toDual_top, inf_bot_eq, Pi.bot_apply]
    · exact (hn _).bot hw
  · intro X A w hw
    rw [← (F.slot X).st_top, hs hw, Seat.draw, hb.top, Seat.st, ofDual_toDual,
      AF.sub_bot, toDual_bot, inf_top_eq]
  · intro Y X m w hw A y
    have lo := hk.read_widen (G := X.thick) m (hl.normal y).read
    have hi := hk.read_widen (G := Side.high.form X.thick)
      ((Side.high.form_ae_le ..).mpr m) (hn y).read
    rw [← hk.resize_eq _ hi (max_lt hw hw)]
    apply congrFun
    apply u
    rw [eq_resize hk (hl.normal _) lo (fun _ hw ↦ hl.read_into m hw _)]
    exact h.into m (pair y)
  · intro X w hw A x
    rw [hk.rk_read (hn x).read hw]
    exact (Side.low.mass_congr (ho x)).trans (Side.high.mass_form _)
  · intro X e w hw A x
    rw [hk.affine _ (b.r.neutral _) (hr e) (hn x).read hw, hxi e]
    have hm : (k.occ _ _ (H.read x)).moment = Side.high.flip.mass (F.occ x) :=
      (Side.high.mass_congr (ho x)).trans (Side.high.moment_form _)
    rw [hm]

theorem both (hb : b.Valid) (hd : ∀ f, K.Regular f → K.Regular f.dual)
    (hl : L.Good) (hr : V.low.Realized L) :
    ∃ D : Deck k b F, D.Good ∧ V.Realized D := by
  have e {X A} (x : (F.slot X).Cut A) : ∃ y, V.pair X.thick A (L.read x) y :=
    (hr X A _).mpr ⟨x, rfl⟩
  let H : SideDeck k b F .high := ⟨fun x ↦ (e x).choose⟩
  have p {X A} (x : (F.slot X).Cut A) : V.pair X.thick A (L.read x) (H.read x) :=
    (e x).choose_spec
  let D : Deck k b F
    | .low => L
    | .high => H
  refine ⟨D, ?_, ?_⟩
  · rintro (_ | _)
    · exact hl
    · exact high_good hk h hb hd hl p
  · intro X A x y
    refine ⟨fun he ↦ ?_, by rintro ⟨v, rfl, rfl⟩; exact p _⟩
    obtain ⟨v, rfl⟩ := (hr X A x).mp ⟨y, he⟩
    exact ⟨v, rfl, unique hk h (p v) he⟩

end Duplex

public theorem socketAPI_of_weaves [Seat.RawAPI] (hw : Socket.WeaveDegrees) : SocketAPI where
  assemble hk hb ha h := Socket.Cut.assemble hw ⟨Seat.RawAPI.laws hk, hb, h⟩ ha
  duplex hk hb ha hd h := by
    have l := Seat.RawAPI.laws hk
    obtain ⟨F, L, s, p, r⟩ := Socket.Cut.assemble hw ⟨l, hb, Duplex.ok_low l h hd⟩ ha
    obtain ⟨D, d, t⟩ := Duplex.both l h hb hd p r
    exact ⟨F, D, s, d, t⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
