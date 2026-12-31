module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Honest.Segment

/-!
# A note backed by valuation charges

A vertical sticker treated as a bond on a crop. Depth D,
Zone aperture κ, cashflow G determined by exact energy prices on all
fractions. Applied to a Brocade coupon.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S : Shape R}

structure Farm.Note {O : Layer S} (M : Farm O) (t : ℝ) (C : M.Crop)
    (D κ : ℝ) (G : (S.Panel → ℝ) → ℝ → ℝ) (e : VDivR M.param) : Prop where
  pos : 0 < D
  aperture : 0 < κ
  bounds (s : M.param.Touch) : t * s.eval e ∈ Set.Icc 0 D
  fund : M.hrz S.principal - κ • M.cl e ∈ M.special.gd.weak
  pay (x y) : C.delta t (M.hrz x) 0 (y • e) = D * (∫ z in (0:ℝ)..y, G x z)
  continuous (x) : Continuous (G x)

namespace Brocade

variable {m : Brocade S} {n : ℕ+} {A : Ordnance S} {c : m.Seal A.D}
  {ν : A.D.Trace} {X : A.Rig} {C : X.farm.Crop} {U : Set A.D.Stone} {e : VDivR X.farm.param}

open LocallyConstant (charFn)

lemma Prize.load (p : m.Prize A c n ν X C) (hd : C.dim = S.dim)
    (he : m.Prices c n U X e) (hU : IsClopen U)
    (x : S.Panel → ℝ) (y : ℝ) :
    ∑ i, (C.row i).eval e * C.load (X.farm.hrz x - y • X.farm.cl e) i =
      (n:ℕ) * (ν (charFn ℝ hU) * m.form.vol (x,y)) := by
  have h := p he hU (List.replicate S.dim (x,y))
  simp only [List.map_replicate] at h
  simp only [Farm.Crop.load,hd]
  rw [h]
  unfold StencilForm.vol
  ring

lemma Trade.note (t : m.Trade A c n) (hc : C.Honest) (hd : C.dim = S.dim)
    (p : m.Prize A c n ν X C) (he : m.Prices c n U X e) (hU : IsClopen U) :
    X.farm.Note A.depth C ((n:ℕ)*A.depth) m.aperture
      (fun x y => ν (charFn ℝ hU) * m.form.vol (x,y)) e where
  pos := mul_pos (Nat.cast_pos.mpr n.pos) A.positive
  aperture := t.pos
  bounds s := by
    refine ⟨mul_nonneg A.positive.le (s.eval_nonneg (t.eff he).effective), ?_⟩
    rw [mul_comm _ A.depth]
    apply mul_le_mul_of_nonneg_left _ A.positive.le
    simpa using s.eval_nonneg (t.below he).effective
  fund := t.fund he
  pay x y := by
    have h := hc.delta_segment A.depth (X.farm.hrz x) 0 e y
    simp only [zero_add, map_smul,mul_assoc,← Finset.mul_sum,p.load hd he hU] at h
    rw [h,← intervalIntegral.integral_const_mul]
    simp_rw [mul_comm ((n:ℕ):ℝ) A.depth, mul_assoc]
  continuous x :=
    continuous_const.mul (m.form.continuous_vol.comp (continuous_const.prodMk continuous_id))

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
