module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Tray
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
import OAI.NumberTheory.Langlands.AG.StampIso
import OAI.NumberTheory.Langlands.AG.EStamp.StampPow

/-!
# Etch a stroke with arbitrary positive rational scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}
open Cup

section
variable {k : Type} [CommRing k]

open Classical in
def ringVal (A : ValEnv k) (w K : ℝ) (I : Ideal A.R) :=
  if I = ⊥ then K else min K (w * A.vIdeal I)

variable (A : ValEnv k) {w K : ℝ}

lemma ringVal_nn (hw : 0 < w) (hK : 0 < K) (I : Ideal A.R) :
    0 ≤ ringVal A w K I := by
  unfold ringVal
  split
  · exact hK.le
  · exact le_min hK.le (mul_nonneg hw.le (A.vIdeal_nonneg _))

lemma ringVal_top (hK : 0 < K) : ringVal A w K ⊤ = 0 := by
  rw [ringVal, ite_eq_right top_ne_bot, A.vIdeal_top, mul_zero, min_eq_right hK.le]

lemma ringVal_pos (hw : 0 < w) (hK : 0 < K) (I : Ideal A.R) (fg : I.FG) (ne : I ≠ ⊤) :
    0 < ringVal A w K I := by
  unfold ringVal
  split
  · exact hK
  next hz =>
    exact lt_min hK (mul_pos hw
      ((A.vIdeal_nonneg _).lt_of_ne' ((A.vIdeal_eq_zero fg hz).not.mpr ne)))

lemma ringVal_span {r : A.R} (hr : r ≠ 0) :
    ringVal A w K (Ideal.span {r}) = min K (w * A.val (A.ι r)) := by
  rw [ringVal, ite_eq_right (mt Ideal.span_singleton_eq_bot.mp hr), A.vIdeal_span hr]

end

variable {M : Farm O} {w K : ℝ}

private lemma formula (s : EStamp M.gd) {m n : ℕ} (mw : 0 < m)
    (pu : 0 < u) (pw : 0 < w) (eq : (w / m) * (n / u) = K)
    (z : M.param.Touch) :
    ringVal z.A (w / u) K (s.ideal.val z.x) =
      (w / m) * (bite (s.pow m) n z / u) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty s.stamp.L z.x
  let r : z.A.R := s.stamp.e.app z.x e.vec
  have g : s.ideal.val z.x = Ideal.span {r} := s.stamp.val_frame e
  have pow : (s.pow m).ideal.val z.x = Ideal.span {r^m} := by
    rw [s.pow_ideal, QIdeal.val_pow, g, Ideal.span_singleton_pow]
  rw [g]
  by_cases hr : r = 0
  · rw [Ideal.span_singleton_eq_bot.mpr ((congrArg (· ^ m) hr).trans (zero_pow mw.ne'))] at pow
    rw [Ideal.span_singleton_eq_bot.mpr hr, ringVal, ite_eq_left rfl,
      bite_bot _ _ _ pow, eq]
  · rw [ringVal_span _ hr, bite_eq _ _ _ (pow_ne_zero _ hr) pow,
      value_pow _ _ hr, ← min_div_div_right pu.le,
      mul_min_of_nonneg _ _ (show 0 ≤ w / m by positivity), eq, min_comm K]
    congr 1
    field_simp

private lemma fracture {x : ℝ} (px : 0 < x) (cx : Till.Cash x) :
    ∃ m n : ℕ, 0 < m ∧ n / (m : ℝ) = x := by
  obtain ⟨q, rfl⟩ := cx
  have h : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast px.le)
  refine ⟨q.den, q.num.toNat, q.den_pos, ?_⟩
  rw [show (q.num.toNat : ℝ) = (q.num : ℝ) from by exact_mod_cast Int.toNat_of_nonneg h]
  exact_mod_cast q.num_div_den

private lemma price_pow (s : EStamp M.gd) (m : ℕ) :
    price (s.pow m) = (m : ℝ) • price s := by
  have eq : EPicR.cls (s.pow m).L = m • EPicR.cls s.L := by
    rw [EStamp.pow_L, EPicR.cls, ELine.cls_pow, natCast_zsmul, map_nsmul]; rfl
  rw [price, price, eq, Nat.cast_smul_eq_nsmul, ← map_nsmul, smul_neg]

def crustOf (s : Stroke M.gd) : QIdeal M.space :=
  (QIdeal.Stamp.ofSec s.L.val s.s).ideal

def chank (s : Stroke M.gd) (v K : ℝ) (z : M.param.Touch) :=
  ringVal z.A v K ((crustOf s).val z.x)

variable [StampAPI] [LiftAPI R.toGround] [PrincipalizeLaw S] [SeasonAPI S]

lemma etch_chank (h : Y.Season d) (s : Stroke Y.gd)
    (pu : 0 < u) (pw : 0 < w) (pK : 0 < K)
    (cu : Till.Cash u) (cw : Till.Cash w) (cK : Till.Cash K) :
    (till Y u).Etch (lift Y u (w • EPicR.pull Y.gdSp s.cl))
      (chank s (w/u) K) {z | chank s (w/u) K z < K} := by
  obtain ⟨m, n, pm, he⟩ := fracture (x := K * u / w) (by positivity) ((cK.mul cu).div cw)
  have eq : (w / m) * (n / u) = K := by
    field_simp at he ⊢
    linear_combination he
  let t : EStamp Y.farm.gd := EStamp.viaInv (L := s.L) s.invariant
  have price' : price t = EPicR.pull Y.farm.gdSp s.cl := by
    have ee : EPicR.cls t.L = -s.cl := by
      change RealCoeff.of s.L.dual.cls = _
      rw [ELine.cls_dual, map_neg]
      rfl
    rw [price, ee]
    exact congrArg (EPicR.pull Y.gdSp) (neg_neg s.cl)
  have form : chank s (w / u) K =
      (w/m) • (fun z => bite (t.pow m) n z / u) :=
    funext (formula t pm pu pw eq)
  have g := (etch_bite h pu (t.pow m) n).smul (cw.div (.nat m)) (by positivity)
  have pr : lift Y u (w • EPicR.pull Y.farm.gdSp s.cl) =
      (w/m) • lift Y u (price (t.pow m)) := by
    have e : (w/m) • price (t.pow m) = w • EPicR.pull Y.farm.gdSp s.cl := by
      rw [price_pow, smul_smul, div_mul_cancel₀ _ (by positivity), price']
    exact ((congrArg (lift Y u) e).symm.trans ((lift Y u).map_smul _ _))
  rw [← pr, ← form] at g
  refine g.mono fun z hz => ?_
  change chank s (w / u) K z < K at hz
  rw [form, Pi.smul_apply, smul_eq_mul] at hz
  exact (div_lt_div_iff_of_pos_right pu).mp
    (lt_of_mul_lt_mul_left (hz.trans_eq eq.symm) (by positivity))

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
