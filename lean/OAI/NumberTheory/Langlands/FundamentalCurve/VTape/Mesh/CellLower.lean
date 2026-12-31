module

public import OAI.NumberTheory.Langlands.CellPressure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Degree.OptInterval

/-! Cell estimate, lower bound on imposed pressure. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac NNReal

variable {R : Arith} [Compatible R]

/-- Tensor degree on rational rectangles, restated. -/
def Rectangle (R : Arith) : Prop :=
  ∀ {B E : R.Bundle} {U : B.Cut} {J : E.Cut} {d e : ℝ}, B.d U = d → E.d J = e →
    (B.tensor E).d (U.tensor J) = ↑(d * rk J + e * rk U)

variable (B E : R.Bundle)

/-- A cell cut, semistable −l. -/
structure Cheap (J : E.Cut) (l : ℝ) : Prop where
  neutral : E.Neutral
  rank : E.rank = 1
  d : E.d J = ↑(-(l * rk J))
  cap : E.degree.capacity J l = 0

abbrev liftL (L : CutTilt B.Cut) : CutTilt (B.tensor E).Cut :=
  L.refMap (tRight _).sub

abbrev pay (L : CutTilt B.Cut) (u : ℝ) (U : B.Cut) :=
  (B.degree + L.charges).reward u U

lemma pay_eq (L : CutTilt B.Cut) (u : ℝ) (U : B.Cut) :
    pay B L u U = B.d U + ↑(u * rk U - L.charge U) := by
  rw [pay, reward, Degree.reward, add_assoc, ← EReal.coe_add, sub_eq_add_neg, Bundle.degree_apply]

lemma pay_of (L : CutTilt B.Cut) (u : ℝ) {U : B.Cut} {d : ℝ} (hd : B.d U = d) :
    pay B L u U = ↑(d + u * rk U - L.charge U) := by
  rw [pay_eq, hd, ← EReal.coe_add, add_sub_assoc]

lemma pay_le {L : CutTilt B.Cut} {u : ℝ} {X U : B.Cut} (hu : U ≤ X) :
    pay B L u U ≤ pot B X L u :=
  Degree.reward_le_capacity _ _ hu

lemma opt (X : B.Cut) (L : CutTilt B.Cut) (u : ℝ) :
    ∃ U, U ≤ X ∧ pay B L u U = pot B X L u := by
  obtain ⟨⟨_,h⟩,e⟩ := (B.degree + L.charges).topOpt_mem (bot_le (a := X)) u
  rw [Degree.optVal_bot] at e
  exact ⟨_,h,e⟩

lemma has_d {L : CutTilt B.Cut} {u : ℝ} {U : B.Cut} {p : ℝ} (h : pay B L u U = p) :
    ∃ d : ℝ, B.d U = d := by
  refine ⟨_,(EReal.coe_toReal ?_ ?_).symm⟩
  · exact B.degree.ne_top U
  · intro he
    rw [pay_eq, he, EReal.bot_add] at h
    exact EReal.coe_ne_bot _ h.symm

lemma pay_super (L : CutTilt B.Cut) (u : ℝ) (U V : B.Cut) :
    pay B L u U + pay B L u V ≤ pay B L u (U ⊔ V) + pay B L u (U ⊓ V) :=
  (B.degree + L.charges).reward_supermod u U V

omit [Compatible R] in
lemma tensor_inf (U V : B.Cut) (J : E.Cut) :
    U.tensor J ⊓ (tRight _).sub V = (U ⊓ V).tensor J := by
  rw [Sb.tensor_eq_inf, Sb.tensor_eq_inf, (tRight_exact _).sub_inf]
  exact inf_right_comm ..

omit [Compatible R] in
lemma charge_tensor (L : CutTilt B.Cut) (U : B.Cut) (J : E.Cut) :
    (liftL B E L).charge (U.tensor J) = L.charge U * rk J := by
  unfold liftL
  induction L with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨l,C⟩
    rw [CutTilt.refMap_cons, CutTilt.charge_cons, CutTilt.charge_cons, ih]
    simp only [gap, tensor_inf B E]
    rw [Sb.rk_tensor, Sb.rk_tensor]
    ring

lemma pay_tensor (rect : Rectangle R) (L : CutTilt B.Cut) (u : ℝ)
    {U : B.Cut} {d : ℝ} (hd : B.d U = d)
    {J : E.Cut} {l : ℝ} (hj : E.d J = ↑(-(l * rk J))) :
    pay (B.tensor E) (liftL B E L) u (U.tensor J) =
      ↑(rk J * (d + u * rk U - L.charge U - l * rk U)) := by
  rw [pay_of _ _ _ (rect hd hj), Sb.rk_tensor, charge_tensor]
  congr 1
  ring

lemma pay_right (rect : Rectangle R) (he : E.Neutral) (hone : E.rank = 1)
    (L : CutTilt B.Cut) (u : ℝ) {U : B.Cut} {d : ℝ} (hd : B.d U = d) :
    pay (B.tensor E) (liftL B E L) u ((tRight _).sub U) = pay B L u U := by
  have z : E.d ⊤ = ↑(-(0 * rk (⊤ : E.Cut))) := by simp [Bundle.d_top, he.deg]
  have r : rk (⊤ : E.Cut) = 1 := (Sb.rk_top _).trans hone
  rw [← Sb.tensor_top, pay_tensor B E rect L u hd z, r, one_mul, zero_mul, sub_zero,
    pay_of _ _ _ hd]

omit [Compatible R] in
lemma charge_mono (L : CutTilt B.Cut) {U V : B.Cut} (hu : U ≤ V) :
    L.charge U ≤ L.charge V := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨l,C⟩
    rw [CutTilt.charge_cons, CutTilt.charge_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (gap_mono_left hu _) l.2) ih

variable {B E}

lemma inf_clear (hB : B.Neutral) {C U : B.Cut} (hC : B.Clear C)
    {d : ℝ} (hd : B.d U = d) :
    ∃ dz : ℝ, B.d (U ⊓ C) = dz ∧ d ≤ dz := by
  have le : (d : EReal) ≤ B.d (U ⊓ C) := calc
    _ = B.d U + B.d C := by rw [hd, (hC : B.d C = 0), add_zero]
    _ ≤ B.d (U ⊔ C) + B.d (U ⊓ C) := B.degree.supermod U C
    _ ≤ _ := add_le_of_nonpos_left (hB.nonpos _)
  have hn : B.d (U ⊓ C) ≠ ⊥ := ((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le le).ne'
  have h := EReal.coe_toReal (B.degree.ne_top _) hn
  change ↑(B.d (U ⊓ C)).toReal = B.d _ at h
  exact ⟨_, h.symm, EReal.coe_le_coe_iff.mp (le.trans h.ge)⟩

omit [Compatible R] in
lemma rk_le (B : R.Bundle) (U : B.Cut) : rk U ≤ B.rank :=
  (rk_mono le_top).trans (Sb.rk_top _).le

variable {J : E.Cut} {l : ℝ≥0} {u : ℝ}

lemma Cheap.deficit_nonneg {l : ℝ} (hj : Cheap E J l) :
    0 ≤ 1 - rk J := sub_nonneg.mpr ((rk_le _ _).trans hj.rank.le)

lemma lower (rect : Rectangle R) (hj : Cheap E J (l : ℝ)) (hu : 0 ≤ u)
    (hB : B.Neutral) (X : B.Cut) {C : B.Cut} (hC : B.Clear C) (L : CutTilt B.Cut) :
    pot B X ((l,C)::L) u - (1 - rk J) * u * B.rank ≤
      pot (B.tensor E) (impose B E X C J) (liftL B E L) u := by
  obtain ⟨U, hx, optU⟩ := opt B X ((l,C)::L) u
  obtain ⟨d, hd⟩ := has_d B optU
  obtain ⟨z, hz, le⟩ := inf_clear hB hC hd
  have bound : U.tensor J ⊔ (tRight _).sub (U ⊓ C) ≤ impose B E X C J := by
    rw [Sb.tensor_eq_inf]
    refine sup_le (le_inf (inf_le_left.trans ((tRight _).sub_mono hx))
      (inf_le_right.trans le_sup_right)) ?_
    refine le_inf ((tRight _).sub_mono (inf_le_left.trans hx))
      (((tRight _).sub_mono inf_le_right).trans le_sup_left)
  have h := (pay_super (B.tensor E) (liftL B E L) u _ _).trans
    (add_le_add (pay_le (B.tensor E) bound) le_rfl)
  rw [pay_tensor B E rect L u hd hj.d, pay_right B E rect hj.neutral hj.rank L u hz,
    pay_of B L u hz, tensor_inf B E, ← inf_assoc, inf_idem,
    pay_tensor B E rect L u hz hj.d, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  rw [pay_of _ _ _ hd, CutTilt.charge_cons, EReal.coe_eq_coe_iff] at optU
  rw [← optU]
  have g := mul_nonneg l.2 (gap_nonneg U C)
  unfold gap at g ⊢
  have slack : 0 ≤ z - d + (L.charge U - L.charge (U ⊓ C)) + u * rk (U ⊓ C)
      + u * (B.rank - rk U) + l * (rk U - rk (U ⊓ C)) := by
    have s := sub_nonneg.mpr (charge_mono B L (inf_le_left (b := C) (a := U)))
    have t := mul_nonneg hu (rk_nonneg (U ⊓ C))
    have p := mul_nonneg hu (sub_nonneg.mpr (rk_le B U))
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr le) s) t) p) g
  linear_combination h + mul_nonneg hj.deficit_nonneg slack

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh
