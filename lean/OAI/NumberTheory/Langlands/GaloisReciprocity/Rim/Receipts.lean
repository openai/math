module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Helix
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostBound
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Rim
open Filter _root_.MeasureTheory ArithmeticIntersections
open scoped Classical

variable {K : Sky} {H : GField} {L : ℝ}
  {π : K.G →ₜ* H.G} {s : Side} {C : Set H.G}
  {X : Shape K} {I : FBand L} {a : ℝ}

variable {S : Static} {F : Surface K S} {A : Alphabet}
  {x : (F.slot X).Flag A} {M : H.G → S.Flag A} {κ : ℝ}

open scoped _root_.Topology ENNReal

/-- Deck height expression. -/
def price (F : Surface K S) (s : Side) (w : ℝ) (v : (F.slot X).Cut A) : EReal :=
  F.xi v + ↑(w * s.flip.mass (F.occ v) : ℝ)

/-- Arithmetic winding cost, stated in terms of deck heights. -/
def Receipts (F : Surface K S) (s : Side) (u : (F.slot X).Flag A) (D : ℝ) : Prop :=
  ∀ w, s.mass X.thick < w → ∃ P : ℝ≥0∞, ∃ p : ℝ → ℝ≥0∞,
    Winding.IntegralBound D P p ∧
      ↑P = price F s w (⊤ : (F.slot X).Cut A) ∧
      ∀ z, ↑(p z) = price F s w (u.ge z)

variable {w D T : ℝ}

theorem price_mono (v : (F.slot X).Cut A) : Monotone (fun w => price F s w v) :=
  fun _ _ le => add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right le (Side.mass_nonneg ..)))

private theorem product_eq (s : Side) (X : Shape K) :
    s.mass X.thick * s.flip.mass X.thick = X.otherMass * X.mass := by
  rcases side_dichotomy X.side s with e|e
  · rw [e, mul_comm]
    rfl
  · rw [e, Side.flip_flip]
    rfl

theorem price_top (hf : F.SlotLaw) (s : Side) (w : ℝ) :
    price F s w (⊤ : (F.slot X).Cut A) =
      ↑((F.fee X).total + (w - s.mass X.thick) * s.flip.mass X.thick : ℝ) := by
  rw [price, Surface.xi, hf.len_top, Fee.bill_top, s.flip.mass_congr hf.occ_top,
    ← EReal.coe_sub, ← EReal.coe_add, sub_mul, product_eq]
  ring_nf

theorem Displays.price_ge (hx : Displays F s π C M x)
    (hf : F.SlotLaw) (hπ : Function.Surjective π)
    (h : Flat X s π C I a) (hκ : 0 < κ) (z : ℝ) :
    price F s (s.mass X.thick) ((helix F x κ).ge z) =
      (F.fee X).bill ((helix F x κ).ge z) := by
  let := Fintype.ofFinite C
  rw [price, Surface.xi, hx.len_ge hf hπ h hκ, hx.mass_ge hf hπ h hκ,
    ← mul_assoc (s.mass _), product_eq, mul_assoc, EReal.sub_add_cancel]

section
variable {U : Screen S} {P : ℝ≥0∞} {p : ℝ → ℝ≥0∞}

/-- Symmetric clip. -/
private def capped (u : U.Flag A) (T : ℝ) : U.Flag A :=
  (u ⊓ .constant T) ⊔ .constant (-T)

private theorem capped_score (u : U.Flag A) (T : ℝ) :
    (capped u T).toScore = u.clip (-T) T := by
  simp [capped, Score.clip]

private theorem capped_range (u : U.Flag A) (hT : 0 ≤ T) :
    (capped u T).InRange (-T) T := by
  rw [capped_score]
  exact Score.inRange_clip _ (by linarith)

private theorem capped_ge (u : U.Flag A) {t} (ht : t ∈ Set.Ioc (-T) T) :
    (capped u T).ge t = u.ge t := by
  rw [capped_score, Score.ge_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]

private theorem capped_bound (f : Fee U) (u : U.Flag A) (hT : 0 ≤ T)
    (hi : Winding.IntegralBound D P p) (h : ∀ z, f.bill (u.ge z) ≤ ↑(p z)) :
    f.toll T (capped u T) ≤ ↑(T * P.toReal + D : ℝ) := by
  refine le_trans ?_ (EReal.coe_le_coe_iff.mpr (hi.bound T hT))
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  refine (f.toll_accrues (capped_range u hT)).mono_ae
    (.coe (hi.integrable (-T) T).1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [capped_ge u hz, EReal.coe_ennreal_toReal (hi.fin _)]
  exact h z

end

private theorem Receipts.pay {u : (F.slot X).Flag A}
    (r : Receipts F s u D) (hf : F.SlotLaw)
    (h : ∀ z, price F s (s.mass X.thick) (u.ge z) = (F.fee X).bill (u.ge z))
    (hT : 0 ≤ T) :
    (F.fee X).pay (capped u T) ≤ ↑D := by
  let g (w : ℝ) : EReal :=
    ↑(T * ((F.fee X).total + (w - s.mass X.thick) * s.flip.mass X.thick) + D : ℝ)
  have cg : Continuous g := EReal.continuous_coe_iff.mpr (by fun_prop)
  let w₀ := s.mass X.thick
  have le : (F.fee X).toll T (capped u T) ≤ g w₀ := by
    refine ge_of_tendsto ((cg.tendsto w₀).mono_left (nhdsWithin_le_nhds (s := Set.Ioi w₀))) ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w₀ < w)
    obtain ⟨P, p, hi, hP, hp⟩ := r w hw
    rw [price_top hf, ← EReal.coe_ennreal_toReal hi.full_fin, EReal.coe_eq_coe_iff] at hP
    unfold g
    rw [← hP]
    apply capped_bound _ _ hT hi
    intro z
    rw [hp, ← h z]
    exact price_mono _ hw.le
  unfold Fee.toll g w₀ at le
  rw [sub_self, zero_mul, add_zero, add_comm (_ * _) D, EReal.coe_add] at le
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp le

/-- The surface winding estimate, reduced to its arithmetic counterpart.
Full costs really matter here because pay is signed. Proportionality of
occupation frequencies ensures exact matching at critical width;
we pass there from strictly wider tapes. -/
theorem Displays.pay (hx : Displays F s π C M x)
    (hf : F.SlotLaw) (hπ : Function.Surjective π)
    (h : Flat X s π C I a) (hκ : 0 < κ)
    (r : Receipts F s (helix F x κ) D) (hT : 0 ≤ T) :
    (F.fee X).pay ((helix F x κ ⊓ .constant T) ⊔ .constant (-T)) ≤ ↑D :=
  r.pay hf (hx.price_ge hf hπ h hκ) hT

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
