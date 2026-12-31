module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Side
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding

/-!
# Terms of each card
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory Limits Lab Collapse

variable {κ : Type} {L : Lab κ} {d : Direction L} {T : Till d}

/-- A support formula signs all subordinate marks. -/
theorem ink_of_formula {dim} (t : T.Valid dim)
    {s} (b : d.desk.Sound s)
    {e a} (f : d.desk.Formula s [e] a) {e'} (h : Dom e' e) :
    T.home.Ink (T.mark e') (Venue.symbol a) (T.register.pay s) := by
  intro X z
  have v : T.sp e' X := by
    obtain ⟨i,k⟩ := t.law.add e' e' X
    exact ⟨2, by decide, by rw [two_smul, ← cancel_mono i.hom, k, z, zero_comp]⟩
  have r := t.register.laws
  exact congrArg _ (r.formula b (t.register.reads b) f (by simp)
    X ⟨r.mono h _ v,trivial⟩)


namespace Pawn


open _root_.CategoryTheory DG PIT Supply Emission Wall Teller Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ}
  {P : Pawn x U F m p}

open Collapse

variable [AngleLaw] (h : P.Fits b n)
  {mode : Seal.Mode} {wage : ((x.scene U F m).sec mode).C.Obj → ℂ} {exact : Prop}
  {g : MvPolynomial (Option F) ℂ} {k : ℝ} {i : ℕ}

-- Composite VP type equalities
set_option backward.isDefEq.lazyProjDelta false


namespace Fits

lemma fea (h : P.Fits b n) : P.Feasible := fun i => (h.fits i).sends.feasible

abbrev till (h : P.Fits b n) (i : ℕ) := (P.D i).berth.till (h.fea i)
abbrev logbook (h : P.Fits b n) (i : ℕ) :=
  (P.D i).berth.logbook (x.scene U F m) (P.D i).door (h.fea i)

theorem passbook (i) : (P.D i).passbook = h.logbook i := (h.fits i).sends.passbook

theorem valid (i mode) : (h.logbook i).Valid mode (F.light n) := by
  rw [← h.passbook]
  exact (h.fits i).valid mode

theorem drawer (i) : (h.till i).Valid (F.light n) := (h.valid i .finite).valid

end Fits

namespace Card

variable (c : P.Card i mode wage (F.light n) exact g k)

def pay (c : P.Card i mode wage (F.light n) exact g k) :=
  (h.till i).register.pay c.script

omit [AngleLaw] in
theorem sound : (P.Q i).dir.desk.Sound c.script :=
  let ⟨_,_,t,_⟩ := c.cost
  t.sound

theorem charge : IsCharge (C := (h.till i).home.C.triCat) (c.pay h) :=
  (h.drawer i).register.charge_pay c.sound

theorem funds : (h.till i).home.Funds ((P.Q i).dir.old F.cone.base) k (c.pay h) := by
  obtain ⟨_,_,t,v⟩ := c.cost
  have f := h.drawer i
  apply Venue.Funds.mono _ f.bench
    (f.direction.safe.maps_closed (F.cone.tube_subset_ctube F.cone.base_mem)) v
  rw [Lab.base, Route.ic_of_zero f.direction.zero]
  exact f.register.funds t

theorem tender : (x.scene U F m).Tender mode (h.till i).home (P.Q i).dir.old
    (h.logbook i).seed (c.pay h) wage := by
  have e := c.pays
  rw [h.passbook] at e
  have a := (h.valid i mode).tender c.script
  rw [e] at a
  exact a

abbrev inkmark (c : P.Card i mode wage (F.light n) exact g k) (r : ℚ≥0) :=
  (h.till i).mark (r • c.sign)

theorem ink (r : ℚ≥0) : (h.till i).home.Ink (c.inkmark h r)
    (Venue.promote (P.path i) (Venue.symbol g)) (c.pay h) := by
  rw [Venue.promote_symbol (by simp [Pawn.path])]
  exact ink_of_formula (h.drawer i) c.sound c.formula (Counter.dom_fraction c.sign r)

theorem self (r) : (c.inkmark h r).Self := (h.drawer i).law.self _


end Card

def axis (F : Face) : Option F → ℚ
  | some _ => 0
  | none => 1

open Classical in
def signAxis (F : Face) (exact : Prop) : Option F → ℝ :=
  if exact then qr (axis F) else -qr (axis F)

namespace Card

variable (c : P.Card i mode wage (F.light n) exact g k)


omit [AngleLaw] in
theorem axis_path :
    (P.path i).vec (qr (axis F)) = -(P.Q i).dir.desk.v c.tip := by
  rw [path, Route.ofRat_vec, rx_qr]
  change qr ((P.Q i).costs.pair (0, (1 : ℚ) • P.v i)) =
    -qr (- (P.Q i).costs.pair (0, c.tip.val))
  rw [one_smul, map_neg, neg_neg, c.val]

variable [ChimeLaw]

theorem translates (r : ℚ≥0) :
    (c.inkmark h r).Translates (h.till i).home.P ((P.path i).vec ((r : ℝ) • signAxis F exact)) := by
  let v : (P.Q i).E →+ ((P.Q i).ι → ℝ) := qr.toAddMonoidHom.comp (P.Q i).relax
  have vm (r : ℚ≥0) (d) : v (r • d) = (r : ℝ) • v d := Counter.v_fraction d r
  rw [map_smul, signAxis]
  split
  · rename_i yes
    obtain ⟨N,e,_⟩ := c.minus yes
    have eq : (r : ℝ) • -v c.tip =
        v (r • c.sign) - v ((r*N) • (P.Q i).costs.scalar) := by
      rw [mul_smul, ← e, smul_add, map_add, vm r c.tip, smul_neg, add_comm, sub_add_cancel_left]
    rw [c.axis_path]
    change (c.inkmark h r).Translates _ ((r : ℝ) • -v c.tip)
    rw [eq]
    exact translate_sub_flat ((h.drawer i).moves _) ((h.drawer i).moves _)
      ((ChimeLaw.get (h.fits i) (h.fea i)).flat _)
  · rename_i no
    rw [map_neg, c.axis_path, neg_neg, ← c.plus no]
    change (c.inkmark h r).Translates _ ((r : ℝ) • v c.sign)
    rw [← vm]
    exact (h.drawer i).moves _

end Card
end Pawn

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
