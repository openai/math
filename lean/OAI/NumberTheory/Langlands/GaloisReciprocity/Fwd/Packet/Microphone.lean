module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Pivot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Registry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
public import OAI.NumberTheory.Langlands.PortPiece
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Hot microphones

The pivot in each orientation of a registered packet is a positive tag of
a hot microphone (plus, in high orientation, a thermal background).
These microphones meet the arithmetic reading condition for winding,
at every fixed score-time.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet

open ArithmeticGeometry.Langlands

open Lab EN Physics Winding

variable (P : Packet) (M : ℕ)

abbrev bank := ALab.ofFinite (P.Pair M)

abbrev outLab : Ori → ALab finiteKit
  | .low => ALab.ofFinite (P.W M)
  | .high => ALab.ofFinite (P.Y M)

def mic (b : Ori) (x : ℝ) (β : P.G M) :
    Port (P.outLab M b).lab (P.bank M).lab :=
  match b with
  | .low => wire (W := P.W M) (.refl _) .low (P.raw M .low x β)
  | .high => {
    get := P.complement M x β
    put w y := ((show P.Y M from y) + w.2 • P.raw M .high x β, w.2)
    get_put _ _ := add_sub_cancel_right _ _
    put_get w := by exact Prod.ext (sub_add_cancel _ _) rfl
    put_put _ _ _ := rfl }

theorem get_mic_low (x : ℝ) (β : P.G M) (w : P.Pair M) :
    (P.mic M .low x β).get w = (P.reveal M x β w : P.W M) :=
  add_comm w.2 _

theorem get_mic_high (x : ℝ) (β : P.G M) (w : P.Pair M) :
    (P.mic M .high x β).get w = P.complement M x β w := rfl

theorem pivot_low (S : Static) (C : Climate S) (x : ℝ) (β : P.G M) :
    pivot C (.refl _) .low (P.raw M .low x β) =
      C.tag (P.mic M .low x β) (temp (P.W M)) := rfl

theorem pivot_high (S : Static) (C : Climate S) (h : C.Valid) (x : ℝ) (β : P.G M) :
    pivot C (.refl _) .high (P.raw M .high x β) =
      C.thermal (P.bank M).lab (-temp (P.W M)) +
        C.tag (P.mic M .high x β) (temp (P.W M)) := by
  let p := wire (.refl _) .high (P.raw M .high x β)
  change C.tag p (-_) = _
  rw [← p.piece_port, h.tag_via_compl, neg_neg]
  congr 1
  apply h.tag_eq_hot (temp_nonneg _)
  intro a b
  rw [Piece.get_port, Piece.get_port, ← Port.orbit_iff_compl]
  rw [Port.Orbit]
  dsimp only [p]
  rw [get_wire_high, put_wire_high]
  rw [Prod.ext_iff]
  simp only [Port.get_refl, Port.put_refl, and_true, get_mic_high,
    Packet.complement, ← eq_sub_iff_add_eq]

section

variable {P} [PeriodRings]

theorem Registry.bank_killed (R : P.Registry) (x : P.bank M) :
    (R.ℓ ^ k M) • x = 0 := by
  have hx (t : P.W M) : (R.ℓ ^ k M) • t = 0 := by
    rw [← R.res, nsmul_eq_mul, Nat.cast_pow, Word.pow_eq_zero, zero_mul]
  exact Prod.ext (funext fun i ↦ hx _) (hx _)

theorem Registry.outLab_killed (R : P.Registry) (b : Ori) (x : P.outLab M b) :
    (R.ℓ ^ k M) • x = 0 := by
  cases b
  · exact congrArg Prod.snd (R.bank_killed M (0, x))
  · exact congrArg Prod.fst (R.bank_killed M (x, 0))

theorem Registry.mic_admits (R : P.Registry) (b : Ori) (x : ℝ) :
    P.Admits (V := P.outLab M b) R.rep (fun β w ↦ (P.mic M b x β).get w) := by
  cases b
  · simp only [get_mic_low]
    exact R.reveal M x
  · exact R.complement M x

theorem Registry.mic_reading (R : P.Registry) (b : Ori) (x : ℝ) (C : Set (P.G M)) :
    IsReading R.rep (k M) (P.F M) C (P.bank M) (P.outLab M b)
      (fun β ↦ (P.mic M b x β).piece) := by
  obtain ⟨L, h⟩ := R.mic_admits M b x
  refine ⟨L, 0, fun σ _ w v ↦ ?_⟩
  rw [zero_add]
  simpa only [map_inv, inv_inv, Port.piece_apply] using ((h σ⁻¹).2.2 w v).symm

end

variable [Nontrivial (P.W M)]

instance outLab_nontrivial (b : Ori) : Nontrivial (P.outLab M b) := by
  cases b
  · exact inferInstanceAs (Nontrivial (P.W M))
  · exact inferInstanceAs (Nontrivial (P.Y M))

def outArity : Ori → ℕ
  | .low => 1
  | .high => P.d

theorem outArity_pos (b : Ori) : 0 < P.outArity b := by
  cases b
  · exact Nat.one_pos
  · exact Fintype.card_pos

omit [Nontrivial (P.W M)] in
theorem card_outLab (b : Ori) :
    Nat.card (P.outLab M b) = Nat.card (P.W M) ^ P.outArity b := by
  cases b
  · exact (pow_one _).symm
  · simpa only [outArity, Nat.card_eq_fintype_card (α := P.ι)] using Nat.card_fun (α := P.ι) (β := P.W M)

omit [Nontrivial (P.W M)] in
theorem card_bank :
    Nat.card (P.bank M) = Nat.card (P.W M) ^ (P.d + 1) := by
  change Nat.card ((P.ι → P.W M) × P.W M) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := P.ι), pow_succ]

theorem mic_rate (b : Ori) :
    Real.log (Nat.card (P.bank M)) / Real.log (Nat.card (P.outLab M b)) =
      (P.d + 1 : ℝ) / P.outArity b := by
  rw [P.card_bank M]
  simp only [card_outLab, Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact mul_div_mul_right _ _ (log_card_pos (P.W M)).ne'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet
