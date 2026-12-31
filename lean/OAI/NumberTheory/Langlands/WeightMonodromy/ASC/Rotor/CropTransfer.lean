module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bay.CropPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-! Transferring low winding reserve through a clear static score. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith

/-- All required degrees are sunny (Lovász superadditivity and USC
for bounded scores). -/
def Sunshine : Prop :=
  ∀ (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L), Sunny D

namespace Bay

variable {R : Arith} [Ambient R] {G : Type} (V : Bay R G)

def night (b : Plate) : ℝ :=
  -(V.tape.d (V.zone b)).toReal

variable {V} {b : Plate} (h : V.Spans b) {Y : R.Bundle} (hy : Y.Neutral)
    (hr : Y.rank = 1)

include h in
theorem Spans.night_nonneg : 0 ≤ V.night b :=
  neg_nonneg.mpr (EReal.toReal_nonpos (h.neutral.nonpos _))

private theorem pays (y : Y.Cut) (c : Y.Clear y) :
    (h.crop.tensor Y).degree ((Sb.pair _ _).right y) =
      ↑(rk y * h.crop.deg) := by
  unfold Bundle.Clear at c
  have rat : Y.Rational y := by rw [← Bundle.d_ne_bot, c]; simp
  rw [← IndepPair.top_rect, Sb.rect_eq_tensor, Bundle.degree_apply,
    Bundle.d_tensor (Bundle.rational_top _) rat, c, Bundle.d_top, zero_mul, add_zero,
    mul_comm, EReal.coe_mul]
  rfl

include hy in
private theorem cyl (t : ℝ) :
    ∃ a, (h.crop.tensor Y).degree.hn.ge t = (Sb.pair _ _).left a := by
  refine ⟨h.crop.hn.ge t, ?_⟩
  change (h.crop.tensor Y).hn.ge t = _
  rw [Bundle.hn_tensor, Bundle.hn_eq_zero.mpr hy, Score.tensor, IndepPair.tensor_zero]
  rfl

include hy hr

private theorem crop_total : (h.crop.tensor Y).degree.total = h.crop.deg := by
  have c : Y.Clear ⊤ := by rw [Bundle.Clear, Bundle.d_top, hy.deg]; simp
  have k := pays h _ c
  have e : rk (⊤ : Y.Cut) = 1 := by rw [Sb.rk_top]; exact hr
  rw [map_top, e, one_mul] at k
  rw [Degree.total, k, EReal.toReal_coe]

variable [Finite G]

include h

/-- Reserve for wound prices transfers from one marker family to that
family plus a clear marker. Loss is controlled by the scalar slot
price and second moments. -/
theorem Spans.transfer (hs : Sunshine) (ok : b.OK) {κ : ℝ} (pos : 0 < κ) (le : κ ≤ 1)
    (X : G → Score Y.Cut) (Z : Score Y.Cut)
    {B c : ℝ} (x : ∀ i, (X i).L2) (bx : ∀ i, (X i).pair (X i) ≤ B)
    (z : Z.L2) (bz : Z.pair Z ≤ B)
    (clear : ∀ s, Y.Clear (Z.ge s))
    (bound : Reserve (V.night b) c (fun t => V.toll Y X (rise b κ t))) :
    Reserve (V.night b) (c + (1 + B) * (1 + 20 * Real.pi) * V.night b)
      (fun t => V.toll Y (fun i => X i + Z) (rise b κ t)) := by
  have e : V.night b = -(h.crop.tensor Y).degree.total := by
    rw [crop_total h hy hr, night, h.rat.d_eq, EReal.toReal_coe]
    rfl
  have np (u) : (h.crop.tensor Y).degree u ≤ 0 := by
    rw [Bundle.degree_apply, h.d_crop Y]
    exact (h.neutral.tensor hy).nonpos _
  have m : rk (⊤ : Y.Cut) = 1 := by rw [Sb.rk_top]; exact hr
  simp_rw [e, h.price_crop _ _ _ _ ok] at bound ⊢
  exact (h.phase Y ok pos le).reserve X m np (cyl h hy) (hs ..) x bx z bz (fun t => by
    rw [pays h _ (clear t), crop_total h hy hr]) bound

end Bay
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
