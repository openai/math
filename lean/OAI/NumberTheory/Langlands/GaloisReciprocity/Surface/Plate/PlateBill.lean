module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack.Polar
import OAI.NumberTheory.Langlands.GaloisReciprocity.ReduceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Excess across nested slots

P8 §72.10. For board cut `x`, its reduction on a larger slot
pays at least an interpolated fee once we pave over the smaller
slot (join with that prefix). We can polarize in `x`: paving
preserves lattice operations on separate copies.
-/

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate

variable {K : Sky} {S : Static} {F : Surface K S}
variable (hf : F.SlotLaw) {X Y : Shape K} (m : X.Starts Y) {A B : Alphabet}

include hf

private theorem corners (x : F.board.Cut A) :
    ∃ y ∈ ({⊥, ⊤} : Set (F.board.Cut finiteKit.unit)),
      rdist x (F.board.push (.bare _) y) ≤ F.board.toRack.apartDist x x := by
  have e : F.board.toRack.apartDist x x = 2 * rk x * (1 - rk x) := by
    let a := F.board.push (.left A A) x
    let b := F.board.push (.right A A) x
    change rdist a b = _
    rw [rdist_eq, show rk (a ⊔ b) = rk a + rk b - rk (a ⊓ b)
      from eq_sub_of_add_eq (rk_sup_add_rk_inf a b)]
    unfold a b
    rw [hf.board_indep (Port.apart A A), Rack.rk_push, Rack.rk_push]
    ring
  rcases le_total (rk x) (1/2) with h | h
  · refine ⟨⊥, by simp, ?_⟩
    rw [e, Rack.push_bot, rdist_comm, rdist_of_le bot_le, rk_bot]
    nlinarith only [h, rk_nonneg x]
  · refine ⟨⊤, by simp, ?_⟩
    rw [e, Rack.push_top, rdist_of_le le_top, Rack.rk_top, hf.board_rank]
    nlinarith only [h, F.board.rk_le_one x]

private theorem bareBoard (x : F.board.Cut finiteKit.unit) : x = ⊥ ∨ x = ⊤ := by
  obtain ⟨y,hy,h⟩ := corners hf x
  rw [Port.bare_unit, Rack.push_refl, Rack.apartDist, Port.eq_bare (.left _ _),
    Port.eq_bare (.right _ _), rdist_self] at h
  rw [rdist_eq_zero.mp (le_antisymm h (rdist_nonneg ..))]
  exact hy

private def pave (x : F.board.Cut A) := F.into m ⊤ ⊔ (F.reduce Y).cut x

private theorem pave_push (p : Port A B) (x : F.board.Cut A) :
    pave m (F.board.push p x) = (F.slot Y).push p (pave m x) := by
  rw [pave, pave, Beam.cut_push, Rack.push_sup, ← hf.into_push, Rack.push_top]

private theorem pave_dist (x y : F.board.Cut A) :
    rdist (pave m x) (pave m y) ≤ rdist x y := by
  have h := rdist_sup_add_rdist_inf (F.into m ⊤) ((F.reduce Y).cut x)
    (F.into m ⊤) ((F.reduce Y).cut y)
  rw [rdist_self, zero_add] at h
  apply ((le_add_of_nonneg_right (rdist_nonneg ..)).trans h).trans
  rw [← one_mul (rdist x y)]
  refine ((F.reduce Y).lip A).rdist_le ?_ x y
  intro u v huv
  rw [Beam.lip_apply, Beam.lip_apply, hf.rk_reduce, hf.rk_reduce, ← mul_sub]
  exact mul_le_mul_of_nonneg_right (F.slot Y).rank_le_one (sub_nonneg.mpr (rk_mono huv))

private theorem len_early (x : F.board.Cut A) :
    F.len (F.into m ((F.reduce X).cut x)) = Y.side.mass X.thick * rk x := by
  let c : NNReal := ⟨rk x, rk_nonneg x⟩
  rw [hf.len_eq, mul_comm]
  apply Eq.trans _ (Y.side.mass_smul c _)
  apply Y.side.mass_congr
  filter_upwards [hf.occ_into m ((F.reduce X).cut x), hf.occ_reduce X x] with z h e
  exact h.trans e

private theorem early (x : F.board.Cut A) :
    F.into m ⊤ ⊓ (F.reduce Y).cut x = F.into m ((F.reduce X).cut x) := by
  rw [← hf.into_crop, ← Beam.cut_comp, hf.crop_reduce]

private theorem len_pave (x : F.board.Cut A) :
    F.len (pave m x) = F.len (F.into m (A := A) ⊤) +
      (Y.mass - Y.side.mass X.thick) * rk x := by
  have h := F.len_mod (F.into m ⊤) ((F.reduce Y).cut x)
  rw [early hf, len_early hf, hf.len_reduce] at h
  unfold pave
  linarith only [h]

private theorem pave_inf {x y : F.board.Cut A}
    (hs : (F.reduce Y).cut (x ⊔ y) = (F.reduce Y).cut x ⊔ (F.reduce Y).cut y) :
    pave m (x ⊔ y) = pave m x ⊔ pave m y ∧ pave m (x ⊓ y) = pave m x ⊓ pave m y := by
  have e : pave m (x ⊔ y) = pave m x ⊔ pave m y := by
    rw [pave, pave, pave, hs]
    rw [sup_sup_sup_comm, sup_idem]
  refine ⟨e, hf.eq_of_len (le_inf (sup_le_sup_left ((F.reduce Y).monotone inf_le_left) _)
    (sup_le_sup_left ((F.reduce Y).monotone inf_le_right) _)) ?_⟩
  apply le_of_eq
  apply add_left_cancel (a := F.len (pave m x ⊔ pave m y))
  rw [F.len_mod, ← e]
  simp only [len_pave hf]
  linear_combination - (Y.mass - Y.side.mass X.thick) * (rk_sup_add_rk_inf x y)

private def delta (X Y : Shape K) :=
  Y.otherMass * Y.side.mass X.thick - X.otherMass * X.mass

variable (hX : X.Regular) (hY : Y.Regular)
include hX hY

private theorem bill_early (x : F.board.Cut A) :
    (F.fee Y).bill (F.into m ((F.reduce X).cut x)) =
      (F.fee X).bill ((F.reduce X).cut x) + ↑(delta X Y * rk x : ℝ) := by
  have h := hf.xi_into m hX hY ((F.reduce X).cut x)
  rw [xi, xi, len_early hf, hf.len_reduce] at h
  rw [← EReal.sub_add_cancel (a := (F.fee Y).bill _) (b := Y.otherMass * _), h,
    sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  unfold delta
  ring_nf

private theorem bill_prefix :
    (F.fee Y).bill (F.into m (A := A) ⊤) = ↑(X.energy + delta X Y : ℝ) := by
  simpa [hf.fee_total hX, hf.board_rank] using bill_early hf m hX hY (⊤ : F.board.Cut A)

private theorem bill_pave (hp : F.Plate Y) (x : F.board.Cut A) :
    (↑(X.energy + delta X Y + (Y.energy - (X.energy + delta X Y)) * rk x : ℝ) : EReal)
      ≤ (F.fee Y).bill (pave m x) := by
  let L := X.energy + delta X Y
  refine Rack.Rigid.polar (X := F.board.toRack) (φ := fun k => L + (Y.energy - L) * k)
    (fun _ x => (F.fee Y).bill (pave m x)) ?_ (fun _ _ => Fee.bill_nonneg _ _)
    ?_ ?_ ?_ (by fun_prop) ?_ x
  · intro A x
    obtain ⟨y,_,h⟩ := corners hf x
    exact ⟨y,h⟩
  · intro A B x y
    obtain ⟨e,f⟩ := pave_inf hf m (hf.reduce_sup_apart (Port.apart A B) Y x y)
    rw [e, f]
    apply (Fee.bill_submod _ _ _).trans
    rw [pave_push hf, pave_push hf, Fee.bill_push, Fee.bill_push]
  · intro x A y c hd ht
    refine hp.anchored _ (fun i => pave m (y i))
      (squeeze_zero (fun _ => rdist_nonneg ..) (fun i => ?_) hd) ht
    rw [← pave_push hf]
    exact pave_dist hf m _ _
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b _ _ hab
    apply le_of_eq
    simp only [smul_eq_mul]
    linear_combination -L * hab
  · intro x
    rcases bareBoard hf x with rfl | rfl
    · simp [pave, bill_prefix hf m hX hY, L]
    · simp [pave, hf.board_rank, hf.fee_total hY]

include m

public theorem bill (hp : F.Plate Y) (x : F.board.Cut A) :
    (F.fee X).bill ((F.reduce X).cut x) ≤ (F.fee Y).bill ((F.reduce Y).cut x) +
      ↑((X.energy - Y.energy) * rk x : ℝ) := by
  have h := (add_le_add (bill_pave hf m hX hY hp x) le_rfl).trans
    ((F.fee Y).bill_submod (F.into m ⊤) ((F.reduce Y).cut x))
  rw [early hf, bill_early hf m hX hY, bill_prefix hf m hX hY, add_left_comm, ← EReal.coe_add,
    ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), sub_eq_add_neg,
    add_comm _ ((F.fee Y).bill _), add_assoc, ← EReal.coe_neg, ← EReal.coe_add] at h
  refine h.trans_eq ?_
  ring_nf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate
