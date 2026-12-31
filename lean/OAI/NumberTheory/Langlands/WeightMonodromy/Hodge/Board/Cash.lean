module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Packing
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Turns.Cascade

/-!
# Cashing the defect

In a center graph signal, adding the static test readings leaves exactly
the reading of the defect image, by the triangular split calculation in
`Cascade`. The W defect lies in X prefix. The E defect is just one
experiment-coordinate prefix.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board

open Langlands

open Langlands.PageMatrix

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {B : Blocks p}
  {t : Run} {J : ℕ} {ρ : Reel} {D : Board A B t J ρ} {Z : Type} [Fintype Z]

namespace Diagram
variable (g : D.Diagram Z)

/-! ### Section through "some" -/

def first : Matrix B.Y B.Y D.R :=
  diagConst (D.hook t.yBits) * diagConst (↑g.α_unit.unit⁻¹ : D.R) * D.yPref

def key : Matrix B.U B.Y D.R :=
  inc B.someU * g.first

lemma q_some :
    g.q * inc B.someU = diagConst (D.jack t.yBits) * diagConst g.α := by
  rw [q, Matrix.mul_assoc, g.corner]

variable (s : D.Sound)
include s

lemma section_mul :
    D.hook t.yBits * ↑g.α_unit.unit⁻¹ * (D.jack t.yBits * g.α) = D.back t.yBits := by
  rw [← g.α_commute.eq, ← mul_assoc, mul_assoc _ _ g.α,
    show (↑g.α_unit.unit⁻¹ : D.R) * g.α = 1 from g.α_unit.unit.inv_mul, mul_one, s.hook_jack]

lemma key_q_some :
    g.key * (g.q * inc B.someU) = inc B.someU * diagConst (D.back t.yBits) := by
  rw [key, Matrix.mul_assoc]
  congr 1
  rw [first, q_some, Matrix.mul_assoc, ← Matrix.mul_assoc D.yPref, s.y_jack]
  simp only [diag_mul]
  rw [g.section_mul s]

lemma q_key : g.q * g.key = D.yPref := by
  rw [key, ← Matrix.mul_assoc, q_some, first, ← Matrix.mul_assoc]
  simp only [diag_mul]
  let j := t.yBits
  let a := D.jack j * g.α
  let b := D.hook j * ↑g.α_unit.unit⁻¹
  have e : a*b*a = a := by
    rw [mul_assoc, g.section_mul s]
    unfold a
    rw [← g.α_commute.eq, mul_assoc, s.jack_back]
  have fac : D.pref j = a * (↑g.α_unit.unit⁻¹ * D.pick j) := by
    unfold a
    rw [← mul_assoc, mul_assoc _ g.α,
      show g.α * (↑g.α_unit.unit⁻¹ : D.R) = 1 from g.α_unit.unit.mul_inv, mul_one]
    rfl
  have ef : a*b*D.pref j = D.pref j := by rw [fac, ← mul_assoc, e]
  rw [← s.pref_y, ← Matrix.mul_assoc, diag_mul, ef]

lemma y_q : D.yPref * g.q = g.q := by
  rw [q, ← Matrix.mul_assoc, s.y_jack]

lemma lift_key (d) : D.liftU d * g.key = g.key := by
  rw [D.liftU_eq, key, ← Matrix.mul_assoc, Matrix.add_mul, paste_inc,
    B.apart_ns.paste_inc, add_zero, Matrix.mul_assoc]
  congr 1
  rw [first, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diag_mul, s.back_hook]

/-! ### Section through "none" -/

def last (d : t.Bits) : Matrix Unit Z D.R :=
  diagConst (D.hook d) * g.split.choose

def spur (d : t.Bits) : Matrix B.U Z D.R :=
  inc B.noneU * g.last d

lemma last_f (d) : g.last d * g.f d = diagConst (D.back d) := by
  rw [last, f, Matrix.mul_assoc, ← Matrix.mul_assoc _ g.defect, g.split.choose_spec,
    Matrix.one_mul, diag_mul, s.hook_jack]

lemma lift_spur (d) : D.liftU d * g.spur d = g.spur d := by
  rw [D.liftU_eq, spur, ← Matrix.mul_assoc, Matrix.add_mul, paste_inc,
    B.apart_sn.paste_inc, zero_add, Matrix.mul_assoc]
  congr 1
  rw [last, ← Matrix.mul_assoc, diag_mul, s.back_hook]

def bump (d) := g.f d * prj B.noneU

def slice (D : Board A B t J ρ) (d) :=
  paste B.noneU B.noneU (diagConst (D.back d))

lemma spur_bump (d) : g.spur d * g.bump d = slice D d := by
  rw [spur, bump, ← Matrix.mul_assoc, Matrix.mul_assoc _ (g.last d), g.last_f s]
  rfl

omit s in
lemma bump_spur (d) : g.bump d * g.spur d = g.f d * g.last d := by
  rw [bump, spur, Matrix.mul_assoc, ← Matrix.mul_assoc (prj _), prj_inc, Matrix.one_mul]

lemma f_regular (d) : g.f d * g.last d * g.f d = g.f d := by
  rw [Matrix.mul_assoc, g.last_f s, f, Matrix.mul_assoc, diag_mul, s.jack_back]

lemma slice_lift (d) : slice D d * D.liftU d = slice D d := by
  rw [slice, D.liftU_eq, mul_add, B.apart_ns.paste_mul, zero_add, paste_mul,
    (diag_idem (s.back_idem d)).eq]

lemma key_cross (d) :
    g.key * g.q * (D.liftU d - slice D d) = D.liftU d - slice D d := by
  rw [D.liftU_eq, slice, add_sub_cancel_right, paste, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ g.q (inc _), g.key_q_some s, Matrix.mul_assoc (inc _),
    (diag_idem (s.back_idem _)).eq]

omit s in
lemma bump_key (d) : g.bump d * g.key = 0 := by
  rw [bump, key, Matrix.mul_assoc, ← Matrix.mul_assoc (prj _),
    B.apart_ns.prj_inc, Matrix.zero_mul, Matrix.mul_zero]

/-! ### Apply cascade -/

variable (z : Z ↪ B.Ax J)

lemma cascade (hz : Allowed z) (d) : Turns.Cascade
    D.pad (D.spanOp d)
    (paste (B.iy J) (B.iu J) g.q) (paste z (B.iu J) (g.bump d))
    (paste (B.iu J) (B.iy J) g.key) (paste (B.iu J) z (g.spur d))
    (paste z (B.iy J) g.slope) (paste (B.iu J) (B.iu J) (slice D d)) := by
  have zy : Apart z (B.iy J) := fun a => (hz a).1
  have zu : Apart z (B.iu J) := fun a => (hz a).2
  constructor
  · exact D.pad_idem
  all_goals simp [D.pad_paste, spanOp, Apart.paste_mul, zy, zu, zy.symm, zu.symm]

  case hk => rw [g.lift_key s]
  case hl => rw [g.lift_spur s]
  case qkq => rw [g.q_key s, g.y_q s]
  case kq => rw [← paste_sub, paste_mul, g.key_cross s]
  case dld => rw [g.bump_spur, bump, ← Matrix.mul_assoc, g.f_regular s]
  case ld => rw [g.spur_bump s]
  case jh => rw [slice_lift s]
  case dk => rw [g.bump_key, paste_zero]

def cash (d) := paste z z (g.f d * g.last d)

lemma cash_idem (d) : IsIdempotentElem (g.cash z d) :=
  paste_idem _ (by rw [IsIdempotentElem, ← Matrix.mul_assoc, g.f_regular s])

lemma remainder_eq (hz : Allowed z) (l d) :
    D.remainder z l g d = (D.read l).pos (g.cash z d) := by
  have c := Turns.cascade (D.read l) (g.cascade s z hz d)
  rw [paste_mul, paste_mul, g.q_key s, paste_mul, g.bump_spur, add_assoc _ (paste z _ _),
    ← paste_add, ← add_assoc] at c
  exact c

omit s in
lemma f_alt [DecidableEq Z] (d) :
    g.f d = diagConst (D.jack d) * g.defect := by
  ext i ⟨⟩
  rw [f, diagConst, diagConst, Matrix.diagonal_mul, Matrix.mul_diagonal,
    (g.comm i d).eq]

end Diagram

open _root_.Filter

public theorem w_counter (s : D.Sound) (d : t.Bits)
    (hd : ∀ᶠ n in t.u.f, d.count n ≤ (t.s n).kx) (l) (g : D.Diagram B.X) :
    let f := D.remainder (B.ix J) l g d
    pairing (D.staticRay l .suffix) f ≤ 0 ∧ 0 ≤ pairing (D.nX l) f := by
  have hz : Allowed (B.ix J) := fun _ => ⟨B.apart_xy J _, B.apart_xu J _⟩
  rw [g.remainder_eq s _ hz]
  have reg := (g.cash_idem s (B.ix J) d).vreg
  constructor
  · have x := ((D.read l).pos_transverse s.topOp_idem reg (by
      simp [topOp, D.pad_paste, yTail, Diagram.cash, add_mul, Apart.paste_mul])).left
    rw [pairing_comm] at x
    exact x.le
  · rw [pairing_comm]
    apply (D.read l).disj_pair reg s.xTail_idem.vreg
    have eq : (1 - D.pref t.xBits) * D.jack d = 0 := by
      rw [sub_mul, s.pref_jack_of_le _ _ hd, one_mul, sub_self]
    rw [xTail, Diagram.cash, paste_mul, g.f_alt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diag_mul, eq]
    simp [diagConst]


public theorem e_counter (s : D.Sound) (d : t.Bits) (a : Fin J) (l l')
    (g : D.Diagram (Fin J)) (unit : IsUnit (g.defect a ()))
    (off : ∀ b, b ≠ a → g.defect b () = 0) :
    D.remainder (B.iz J) l g d = D.cell l' d a := by
  have e : g.f d = Matrix.single a () (D.jack d * unit.unit) := by
    rw [g.f_alt]
    ext b ⟨⟩
    by_cases h : b = a
    · subst b
      simp [diagConst]
    · simp [diagConst, off b h, Ne.symm h]
  have fix : Matrix.single a a (D.pref d) * g.f d = g.f d := by
    rw [e, Matrix.single_mul_single_same, ← mul_assoc, s.pref_jack]
  have lift : g.f d * Matrix.single () a (↑unit.unit⁻¹ * D.pick d) =
      Matrix.single a a (D.pref d) := by
    rw [e, Matrix.single_mul_single_same, ← mul_assoc, mul_assoc (D.jack d),
      Units.mul_inv, mul_one]
    rfl
  have hz : Allowed (B.iz J) := fun _ => ⟨B.apart_zy J _, B.apart_zu J _⟩
  rw [g.remainder_eq s _ hz, ← s.cell_static l, cell, ← paste_single]
  apply Turns.same_pos
  · rw [Diagram.cash, paste_mul, ← lift, ← Matrix.mul_assoc, g.f_regular s]
  · rw [Diagram.cash, paste_mul, ← Matrix.mul_assoc, fix]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board
