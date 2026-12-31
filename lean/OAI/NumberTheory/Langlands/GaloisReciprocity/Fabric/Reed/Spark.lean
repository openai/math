module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Dawn

/-!
# Spot laws needed from diagonal valuation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r s : Reed A) {X : B.R.N}

def high : Bool := decide (r.y = s.y)

def ray (w : NNReal) (f : Profile T.K) (x : r.Pan X) (z : T.Z) (d : ℝ) : ℝ :=
  gap ⊤ ((s.diag z d).sp (r.stamp w x) ⊔ (s.diag z d).sp (r.net w f X))

variable [SecondCountableTopology T.K]

class Spark : Prop where
  deep {X : B.R.N} {q p f} (hp : Native q p) (hf : Native q f) {w : NNReal}
    (hw : p.mass + f.mass < w) {x : r.Pan X} (hk : r.Local q x) (hx : r.slot p X ≤ x) :
    ∃ o : Profile T.K, o.mass = x.colen ∧ o.moment = r.thermal x ∧
      ∀ {z : T.Z} {d : ℝ}, 0 ≤ d → Deep (r.high s) p f z d →
        r.ray s w f x z d = gleam (r.high s) o f z
  buried {q p f} (hp : Native q p) (hf : Native q f) {w : NNReal}
    (hw : p.mass + f.mass < w) (X : B.R.N) {z : T.Z} {d : ℝ} (hd : 0 < d)
    (h : Buried (r.high s) p f z d) :
    (s.diag z d).sp (r.den w p X) ≤ (s.diag z d).sp (r.net w f X)

open TimeGroup _root_.MeasureTheory Filter

variable [s.DL] [HaveDiagLength] [B.Valid] [T.Valid]

theorem colen_sourcePan (w : NNReal) (f D : Profile T.K) (x : r.Pan X) :
    (r.sourcePan s w f D x).colen = ∫ z, r.ray s w f x z (D z) ∂kappa T.K := by
  let m : Motif T (A.tapeWire w ⊗ₒ X) :=
    .join (.red D (r.stamp w x)) (.red D (r.net w f X))
  have hm : m.extent ≤ D := sup_le le_rfl le_rfl
  change (s.pan m).colen = _
  rw [DL.rank hm, Profile.mass, ← integral_mul_const,
    ← integral_sub (D.integrable.mul_const _) (DL.integrable hm)]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [m]
  rw [ray, gap, top_inf_eq, s.diag_rk_top, max_eq_left (D.nonneg_apply _), sight_join,
    sight_sp, sight_sp]

omit [s.DL] [HaveDiagLength] [B.Valid] [T.Valid] [A.Valid] [B.R.NeutralTensor] in
theorem fog (A : T.Atlas) (q : LieQuotient T.K) {p : Profile T.K} {w : NNReal} (h : p.mass < w) :
    ∀ᶠ f in drain A, p.mass + f.mass < w ∧ ∃ q', q ≤ q' ∧ Native q' f := by
  filter_upwards [small A (half_pos (sub_pos.mpr h)), drain_stage A] with f hf k
  obtain ⟨_,q',hq'⟩ := k
  exact ⟨by linarith, q ⊔ q', le_sup_left, hq'.mono le_sup_right⟩

variable [r.Spark s]

theorem score : r.Score s where
  eq {X q p} hp {w} hw {x} hk hx := by
    filter_upwards [fog A q hw] with f hf
    obtain ⟨h,q',hqq,hf⟩ := hf
    obtain ⟨o,hm,ht,e⟩ := Spark.deep (s := s) (hp.mono hqq) hf h (hk.mono hqq le_rfl) hx
    filter_upwards [deep_large (r.high s) p f] with D hD
    have k : (r.sourcePan s w f D x).colen = (gleam (r.high s) o f).mass := by
      rw [colen_sourcePan, Profile.mass]
      exact integral_congr_ae (Eventually.of_forall fun z => e (D.nonneg _) (hD z))
    rw [k, gleam_mass, hm, ht]
    by_cases b : r.y = s.y <;> simp [high,b,wt,balance,mul_comm]

variable {q : LieQuotient T.K} {p c : Profile T.K} {w : NNReal}

theorem dispel_margin (hp : Native q p) (hk : Continuous p) (hw : p.mass < w)
    (hc : c.Margin (r.turn s p)) (X) :
    ∀ᶠ f in drain A, s.red c (r.den w p X) ≤ s.red c (r.net w f X) := by
  have hc' : c.Margin (if r.high s then p else p.dual) := by simpa [high,turn] using hc
  filter_upwards [fog A q hw, (buried_margin _ _ hk _ hc').filter_mono (drain_le_thin A)]
    with f hf k
  obtain ⟨h,q',hqq,hf⟩ := hf
  change s.pan (.red c (r.den w p X)) ≤ s.pan (.red c (r.net w f X))
  rw [s.sight_le_ae (p := c) le_rfl le_rfl]
  filter_upwards with z
  rw [sight_sp, sight_sp]
  rcases (c.nonneg_apply z).eq_or_lt with hz|hz
  · rw [← hz]
    have e := s.mark_zero z 0 (A.tapeWire w ⊗ₒ X)
    rw [s.mark_d] at e
    exact le_top.trans (e.ge.trans bot_le)
  · exact Spark.buried (hp.mono hqq) hf h X hz (k z hz.ne')

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
