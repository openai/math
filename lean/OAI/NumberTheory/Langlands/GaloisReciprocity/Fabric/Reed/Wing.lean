module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Win
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampGamma

/-!
# Stamp rank via optimization; the negative wing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

def wing (x : r.Pan X) (d : (duo T).pred X) (w : NNReal) :=
  r.sec w d ⊓ r.stamp w x

theorem wing_rank (x : r.Pan X) (d : (duo T).pred X) (w : NNReal) :
    rk (r.wing x d w) = rk (r.sec w d) - gap (r.sec w d) (r.stamp w x) := by
  rw [wing, gap]
  ring

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [GammaAPI]
  {v w : NNReal} {x : r.Pan X}

theorem sec_rad (h : v ≤ w) (d : (duo T).pred X) (i) :
    (duo T).pre (A.rad i v.prop w.prop ▷ₐ X) (r.sec w d) = r.sec v d :=
  (A.gammaLaws _ v.prop).rad h i d

variable [r.Stamped]

theorem wing_rad (hx : r.Woven x) (h : v ≤ w) (d : (duo T).pred X) (i) :
    (duo T).pre (A.rad i v.prop w.prop ▷ₐ X) (r.wing x d w) = r.wing x d v := by
  rw [wing, wing, (duo T).pre_inf, sec_rad r h, r.stamped.rad h i hx]

theorem gap_sec_mono (hx : r.Woven x) (h : v ≤ w) (d : (duo T).pred X) :
    gap (r.sec v d) (r.stamp v x) ≤ gap (r.sec w d) (r.stamp w x) := by
  let i : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← r.sec_rad h d i, ← r.stamped.rad h i hx]
  exact (duo T).gap_pre _ _ _

variable [r.M.R.Coherent] [A.Unit] [r.e.Valid]

omit [r.Stamped] in
theorem rk_sec (w : NNReal) (d : (duo T).pred X) :
    rk (r.sec w d) = (r.M.bundle X).degree.capacity (r.M.cut d) w := by
  have h := (A.gammaLaws r.y w.prop).rank r.e d
  rw [Tower.Atlas.Unit.mult, one_mul] at h
  exact h

theorem wing_rise (hx : r.Woven x) (h : v ≤ w) (d : (duo T).pred X) :
    rk (r.wing x d w) ≤ rk (r.wing x d v) + ((w:ℝ)-(v:ℝ))*rk d := by
  have k := (r.M.bundle X).degree.capacity_sub_le (r.M.cut d)
    (show (v : ℝ) ≤ w from h)
  rw [r.rk_pred, ← r.rk_sec, ← r.rk_sec] at k
  rw [wing_rank, wing_rank]
  linarith only [k, r.gap_sec_mono hx h d]

variable [HaveDiagLength] [r.M.R.IsDense] [r.M.R.FormComplete]
  {d : (duo T).pred X} {t : ℝ}

theorem wing_lower (hx : r.Ready x) (h : r.Win x t d) (w : NNReal) :
    r.bud x t + ((w:ℝ)-t)*rk d ≤ rk (r.wing x d w) := by
  obtain ⟨_,k⟩ := hx.fits
  rw [r.wing_rank, le_sub_iff_add_le, r.rk_sec]
  exact (add_le_add_right (r.gap_sec w k d) _).trans (h.base_le hx.bound w)

variable [r.Fledged]

theorem rk_stamp (hx : r.Ready x) (hw : 0 < (w : ℝ)) :
    rk (r.stamp w x) = r.bud x w := by
  refine (Fledged.upper hx hw).antisymm ?_
  obtain ⟨d,h⟩ := hx.win w
  have k := r.wing_lower hx h w
  rw [sub_self, zero_mul, add_zero] at k
  exact k.trans (rk_mono inf_le_right)

theorem wing_at (hx : r.Ready x) (hw : 0 < (w : ℝ)) (h : r.Win x w d) :
    r.wing x d w = r.stamp w x := by
  apply eq_of_le_of_rk_ge inf_le_right
  rw [r.rk_stamp hx hw]
  simpa only [sub_self, zero_mul, add_zero, wing] using r.wing_lower hx h w

theorem rk_wing (hx : r.Ready x) (h : r.Win x t d) (ht : 0 < t) (hw : t ≤ w) :
    rk (r.wing x d w) = r.bud x t + ((w:ℝ)-t)*rk d := by
  refine le_antisymm ?_ (r.wing_lower hx h w)
  let v : NNReal := ⟨t,ht.le⟩
  have k := r.wing_rise hx.woven (show v ≤ w from hw) d
  rwa [r.wing_at hx (w := v) ht h, r.rk_stamp hx (w := v) ht] at k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
