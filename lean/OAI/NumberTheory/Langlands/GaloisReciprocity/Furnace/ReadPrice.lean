module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Envelope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Prices of reads

Converting between slot bill and ambient height. The formula for reduced
cuts in particular is independent of the relative ranking of the slot
(since the scaling of height uses both masses).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}

structure FurnaceData (D : Deck k b F) : Prop where
  mech (A : Alphabet) : Mechanics k (b.r.tile A)
  good : D.Good
  slot : F.SlotLaw
  ignite : F.IgniteLaw

theorem fit {s : Side} {w : ℝ} (hw : s.mass X.thick < w) :
    (s.form X.thick).mass < w := by rwa [s.mass_form]

private theorem occ_reduce (h : F.SlotLaw) (s : Side)
    (X : Shape K) (u : F.board.Cut A) :
    s.mass (F.occ ((F.reduce X).cut u)) = rk u * s.mass X.thick := by
  let r : NNReal := ⟨rk u, rk_nonneg u⟩
  rw [← s.mass_form, ← s.mass_form X.thick]
  have he := (s.form_ae_eq (F.occ ((F.reduce X).cut u)) (r • X.thick)).mpr (h.occ_reduce X u)
  rw [Profile.mass, integral_congr_ae he, ← Profile.mass, s.form_smul,
    Profile.mass_smul]
  exact rfl

theorem fuel_nonneg (x : (F.slot L).Cut A) : 0 ≤ F.fuel x :=
  add_nonneg ((F.fee L).bill_nonneg x)
    (EReal.coe_nonneg.mpr (mul_nonneg L.mass_nonneg L.otherMass_nonneg))

namespace FurnaceData

theorem mono (h : FurnaceData D) (s : Side)
    {x y : (F.slot X).Cut A} (hxy : x ≤ y) : (D s).read x ≤ (D s).read y :=
  inf_eq_left.mp (by rw [← (h.good s).read_inf, inf_eq_left.mpr hxy])

private theorem occ_le (h : FurnaceData D) (s : Side)
    (x : (F.slot X).Cut A) : s.mass (F.occ x) ≤ s.mass X.thick := by
  obtain ⟨w, hw⟩ := exists_gt (s.form X.thick).mass
  let v : (F.slot X).Cut A := (F.reduce X).cut (⊤ : F.board.Cut A)
  have e : x ≤ v := by simp [v]
  have hr := rk_mono (h.mono s e w)
  rw [(h.good s).rk_read hw, (h.good s).rk_read hw v, occ_reduce h.slot, Rack.rk_top,
    h.slot.board_rank, one_mul] at hr
  exact hr

variable {w : ℝ}

theorem ht_le (h : FurnaceData D) (s : Side)
    (hx : X.Regular) (hw : s.mass X.thick < w)
    (x : (F.slot X).Cut A) :
    k.ht (b.r.tile A) w ((D s).read x w) ≤
      (F.fee X).bill x + ↑(w * s.flip.mass X.thick : ℝ) := by
  rw [(h.good s).ht_read hx (fit hw), Surface.xi, Surface.len]
  refine add_le_add ?_ (EReal.coe_le_coe_iff.mpr ?_)
  · rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact add_le_of_nonpos_right (EReal.coe_nonpos.mpr (neg_nonpos.mpr
      (mul_nonneg X.otherMass_nonneg (mul_nonneg X.mass_nonneg (rk_nonneg x)))))
  · exact mul_le_mul_of_nonneg_left (h.occ_le _ x) ((s.mass_nonneg _).trans hw.le)

theorem ht_reduce (h : FurnaceData D) (s : Side)
    (hx : X.Regular) (hw : s.mass X.thick < w) (u : F.board.Cut A) :
    k.ht (b.r.tile A) w ((D s).read ((F.reduce X).cut u) w) =
      (F.fee X).bill ((F.reduce X).cut u) +
        ↑((w - s.mass X.thick) * s.flip.mass X.thick * rk u : ℝ) := by
  rw [(h.good s).ht_read hx (fit hw), Surface.xi, h.slot.len_eq,
    occ_reduce h.slot, occ_reduce h.slot, sub_eq_add_neg, add_assoc, ← EReal.coe_neg,
    ← EReal.coe_add]
  congr 2
  rw [Shape.otherMass]
  cases X.side <;> cases s <;> simp only [Side.flip] <;> ring

theorem rk_reduce (h : FurnaceData D) (s : Side)
    (hw : s.mass X.thick < w) (u : F.board.Cut A) :
    rk ((D s).read ((F.reduce X).cut u) w) = s.mass X.thick * rk u := by
  rw [(h.good s).rk_read (fit hw), occ_reduce h.slot, mul_comm]

theorem ht_top (h : FurnaceData D) (s : Side)
    (hx : X.Regular) (hw : s.mass X.thick < w) :
    k.ht (b.r.tile A) w ((D s).read (⊤ : (F.slot X).Cut A) w) =
      ↑(X.energy + (w - s.mass X.thick) * s.flip.mass X.thick : ℝ) := by
  have ht := h.ht_reduce s hx hw (⊤ : F.board.Cut A)
  rwa [Beam.cut_top, Fee.bill_top, h.slot.fee_total hx, Rack.rk_top, h.slot.board_rank,
    mul_one, ← EReal.coe_add] at ht

theorem rk_top (h : FurnaceData D) (s : Side)
    (hw : s.mass X.thick < w) :
    rk ((D s).read (⊤ : (F.slot X).Cut A) w) = s.mass X.thick := by
  have hr := h.rk_reduce s hw (⊤ : F.board.Cut A)
  rwa [Beam.cut_top, Rack.rk_top, h.slot.board_rank, mul_one] at hr

end FurnaceData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
