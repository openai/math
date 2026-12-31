module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Strike
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.StackBill
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# The impulse budget

A return oscillation along a thermal line contracts radius, and
nearly collects the opposite thermal reading with sign reversed.
Test also against the *joint* cold tag of the port and its neighbor.
On return it implies a neighboring cold reading bound. Use this to
pay for a short positive translation on the neighboring port.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN Fwd Physics

variable {S : Static} {A B D E : Alphabet} {C : Climate S}

namespace Climate.Valid

variable (h : C.Valid) (X : Screen S)

private theorem energy (x y : X.Flag A) :
    pairing (x+y) (x+y) = pairing x x + pairing y y + 2 * pairing x y := by
  rw [← Score2.coneAdd_eq, pairing_coneAdd_self]

include h

theorem bounce (p : Port A B) (w : X.Flag B) (t : ℝ) :
    let c := C.bell X p (-t)
    let g := C.bell X p t
    let z := w + c + g
    pairing z z ≤ pairing w w ∧ -pairing w c - pairing w w / 2 ≤ pairing z g := by
  intro c g z
  have e : pairing g g = pairing c c := by
    rw [h.pairing_bell, h.pairing_bell]
    ring
  constructor
  · have opp : pairing (w+c) g + pairing (w+c) c ≤ 0 := h.pairing_bell_neg ..
    rw [energy _ (w+c), energy]
    linarith only [e, opp, X.pairing_add_ge w c c]
  · have nn : 0 ≤ pairing z z := by rw [pairing_self]; positivity
    rw [energy _ (w+c), energy] at nn
    apply le_trans _ (X.pairing_add_ge (w+c) g g)
    linarith only [e, nn]

theorem bounce_neighbor (p : Port (A.prod B) D) (w : X.Flag D) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    let r := (Port.right _ _).trans p
    let l := (Port.left _ _).trans p
    let z := w + C.bell X r (-R * t) + C.bell X r (R * t)
    pairing z z ≤ pairing w w ∧
    pairing w (C.bell X p (-t)) - pairing w (C.bell X r (-t)) - pairing w w / (2 * R)
      ≤ pairing z (C.bell X l (-t)) := by
  rw [neg_mul]
  intro r l z
  let T := C.bell X p (-t)
  let c := C.bell X r (-(R * t))
  let g := C.bell X r (R * t)
  have J : pairing w T ≤ pairing z T := by
    apply le_trans _ (X.pairing_add_ge (w+c) g T)
    have e : pairing c T + pairing g T = 0 := by
      rw [h.pairing_bell_trans, h.pairing_bell_trans]
      ring
    linarith only [e, X.pairing_add_ge w c T]
  obtain ⟨rad, b⟩ := h.bounce X r w (R*t)
  refine ⟨rad, ?_⟩
  have left : C.bell X l (-t) = T + C.bell X r t := by
    have e := h.bell_cancel X (Port.apart A B) (-t)
    change _ = C.bell X (.refl _) _ + _ at e
    unfold T l r
    rw [bell_trans, e, Rack.run_add, ← bell_trans, Port.refl_trans, ← bell_trans, neg_neg]
  rw [left]
  apply le_trans _ (X.pairing_add_right_ge ..)
  rw [sub_sub, sub_eq_add_neg]
  apply add_le_add J
  change -pairing w (C.bell X r (-(R*t))) - pairing w w / 2 ≤
    pairing z (C.bell X r (R*t)) at b
  rw [← mul_neg, h.bell_scale X _ hR.le, pairing_dilate_right _ _ hR.le,
    h.bell_scale X _ hR.le, pairing_dilate_right _ _ hR.le] at b
  apply (mul_le_mul_iff_right₀ hR).mp
  refine le_trans (le_of_eq ?_) b
  field_simp
  ring

theorem nudge (p : Port A B) (z : X.Flag B) (t : ℝ) {r e : ℝ}
    (hr : r ≤ pairing z (C.bell X p (-t))) (he : pairing z z ≤ e) {d : ℝ}
    (hd : X.rank * (t * t * Real.log (Nat.card A)) = d)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    let w := z + C.bell X p (Δ * t)
    r - d * Δ ≤ pairing w (C.bell X p (-t)) ∧
      dist w 0 ^ 2 ≤ e - 2 * Δ * r + d * Δ ^ 2 := by
  subst d
  intro w
  constructor
  · apply le_trans _ (X.pairing_add_ge ..)
    rw [h.pairing_bell]
    linarith only [hr]
  · unfold w
    rw [← pairing_self, energy, h.pairing_bell, h.bell_scale X _ hΔ, pairing_dilate_right _ _ hΔ]
    have n : pairing z (C.bell X p t) ≤ -r := by
      linarith only [hr, h.pairing_bell_neg X p t z]
    linarith only [he, mul_le_mul_of_nonneg_left n hΔ]

variable {W : Type} [Finite W] [CommRing W] {υ : Type} [Fintype υ]
    (p : Port (GroupLab W υ) A) (y : X.Flag A) (x : State C.G (WordLab W)) (r : υ → W)

omit h in
private theorem tug_col :
    (Port.right _ _).trans (tug p r).symm.port = wire p .high r := by
  refine Port.ext (fun a z ↦ ?_)
  rw [put_wire_high]
  change (p.put (p.put _ (p.get a.1 - a.2 • r)) (p.get (p.put _ _) + z • r), z) = _
  rw [p.get_put, p.put_put]

private theorem tug_joint :
    C.bell X ((p.prod (.refl _)).trans (tug p r).symm.port) (-temp W) =
      C.bell X (p.prod (.refl (WordLab W))) (-temp W) := by
  apply h.bell_cold X (neg_nonpos.mpr (temp_nonneg _))
  intro a b
  rw [Port.orbit_trans, and_iff_right (Port.orbit_port ..)]
  let q := p.prod (.refl (WordLab W))
  have e (v) : q.Orbit v ((tug p r).symm.port.get v) :=
    q.orbit_put v (p.get v.1 - v.2 • r, v.2)
  exact ⟨fun h ↦ (e a).trans (h.trans (e b).symm),
    fun h ↦ (e a).symm.trans (h.trans (e b))⟩

theorem budget :
    let w := X.run (tug p r).port (X.adjoin y (gas W C x))
    charge C p X y + price C p .high X y x r ≤
      pairing w (C.bell X (p.prod (.refl _)) (-temp W)) -
      pairing w (C.bell X (.right _ _) (-temp W)) := by
  dsimp only
  rw [← Rack.pairing_run_symm, ← Rack.pairing_run_symm, ← bell_trans, ← bell_trans,
    h.tug_joint, tug_col, h.bell_lr X (p.prod _), Port.left_prod, Port.right_prod, Port.refl_trans]
  refine le_trans ?_ (sub_le_sub_right (X.pairing_add_right_ge ..) _)
  rw [h.pairing_left, h.pairing_right_plain, price, charge, ← Score2.pairing_eq,
    ← Score2.pairing_eq, pivot, ← bell, ← bell, h.plain_eq, pole]
  exact le_of_eq (by ring)

theorem priced [Nontrivial W] : Priced C p X where
  nonneg b y x r := h.price_nonneg ..
  zero b y x := h.price_zero ..
  stack_nonneg _ _ _ _ _ _ := h.stackPrice_nonneg ..
  stack_le y _ _ _ _ sp r := h.stackPrice_le X p .low y sp r
  combine y x z c r s := Interference.price_combine p X y x z h c r s
  cost y x z r s _ _ _ _ := h.strike_price X p y x z r s _ _
  seed z r _ _ ht hu := h.price_seed X p z r ht hu
  energy y x r R Δ hR hΔ := by
    let w := X.run (tug p r).port (X.adjoin y (gas W C x))
    have e := h.bounce_neighbor X (p.prod (.refl _)) w (temp W) hR
    dsimp only at e
    rw [Port.right_prod, Port.refl_trans, Port.left_prod] at e
    have en : dist y 0 ^ 2 + X.rank * dist (gas W C x) 0 ^ 2 = pairing w w := by
      rw [Rack.pairing_run, X.pairing_adjoin (h.mean_gas ..) (h.mean_gas ..),
        pairing_self, pairing_self]
    rw [en]
    dsimp only
    conv =>
      lhs; rhs; rw [charge, ← Score2.pairing_eq]
    exact h.nudge (d := X.rank * (Fintype.card υ : ℝ)) X (keeps p) _ (temp W)
      ((sub_le_sub_right (h.budget X p y x r) _).trans e.2) e.1
      (by rw [← sq]; exact congrArg (X.rank * ·) (temp_sq_mul_card_fun W υ)) hΔ

end Climate.Valid

theorem Physics.priceAPI : Physics.PriceAPI where
  get h _ _ _ _ _ _ _ p X := h.priced X p

end OAI.NumberTheory.Langlands.GaloisReciprocity
