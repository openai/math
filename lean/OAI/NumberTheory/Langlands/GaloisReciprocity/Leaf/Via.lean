module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Crown
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Station
public import OAI.Analysis.Langlands.Energy.SizedAPI.Sized
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Absorb
import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Settle

/-!
It remains to build reception stations using arithmetic contacts.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Tiles Angular FundamentalCurve _root_.Filter Analysis.Langlands.Energy

private theorem funds {K : Sky} (r : Ribbon K) (s : Side) {b : Band} (hb : b.Good)
    {G C D P : ℝ} (hg : 0 ≤ G) (hc : 0 ≤ C) (hp : 0 < P)
    {m : ℕ} (hm : Absorbs m (256*(G+C)*(D*8)^2*4) 4) :
    256*(G*rate r s b+C*rate r s b)*(D*gran b P/P)^2 ≤ b.cost s m := by
  have hv := hb.vol_pos s
  have hw := hb.wp
  have hf : r.D.factor ^ 2 ≤ 4 := by nlinarith [r.D.le, r.D.ge]
  rw [rate_eq, gran, Band.cost, add_zero, one_div]
  calc
    _ = b.vol s * (256*(G+C)*(D*8)^2*r.D.factor^2 * b.w⁻¹^4) := by
      field_simp
    _ ≤ b.vol s * (256*(G+C)*(D*8)^2*4 * b.w⁻¹^4) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hm.bound (by simpa using two_le_rate hb (P := 0) le_rfl)) hv.le

variable [HaveScene] [SizedAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}

public theorem canopy_of_reception {L : ℝ} (hL : 0 ≤ L) (h : Reception q L) :
    ∀ᶠ m in atTop, Canopy q m := by
  obtain ⟨C,hc⟩ := stageBudget q
  obtain ⟨D,hD,hg⟩ := SizedAPI.grid q.G
  filter_upwards [crown q, eventually_absorbs (256*(first D C+L)*(D*8)^2*4) 4] with m crown hm
  apply crown
  intro _ c _ k r hr S F hf a ha A _ _ d hd s b hb P hP
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hk := gran_big hb hP
  have hk' : P ≤ gran b P := by linarith only [hp, hk]
  obtain ⟨grid,hsize⟩ := hg _ (hP.trans hk')
  obtain ⟨p⟩ := stencil hr s hb hc hD hP grid hsize
  have hM : P ≤ D * gran b P := hk'.trans (le_mul_of_one_le_left (hp.le.trans hk') hD)
  obtain ⟨st⟩ := h k hf ha hd r s hb p.regular (hP.trans hM)
  have hg : 0 ≤ first D C := by
    unfold first
    have h₁ := zero_le_one.trans hc.one_le
    have h₂ := zero_le_one.trans hD
    positivity
  have hrate := rate_nonneg r s b
  exact p.pays hf st (mul_nonneg hg hrate) (mul_nonneg hL hrate) hP hM
    (funds r s hb hg hL hp hm) hm.1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
