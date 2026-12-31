module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.Probability.Langlands.ReplicaField
import OAI.NumberTheory.Langlands.WireSys.ReplicaDense

/-!
# Simultaneous window descent

Assumes replica-Cauchy sequences of stamps can be realized.
The rank-polarization median produces such a sequence, along with
an error bound on any realization. The estimates work simultaneously
for all evaluations.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace WireSys.Sample

private lemma avg_pair {C : Ac} [Tensor C] {S : WireSys C} {X : C} (a b : S.Sample X) :
    (a.meet b).avg + (a.join b).avg = a.avg + b.avg ∧ a.avg ≤ (a.join b).avg := by
  have e : rk a.p / S.mass a.Y =
      rk (S.ten.cyl12 b.Y a.p) / (S.mass a.Y * S.mass b.Y) := by
    rw [S.rk_cyl12, mul_div_mul_right _ _ b.pos.ne']
  dsimp only [avg, meet, join]
  rw [mass_tensor, e]
  constructor
  · rw [← add_div, add_comm, rk_sup_add_rk_inf, add_div, S.rk_cyl13,
      mul_comm (S.mass a.Y), mul_div_mul_right _ _ a.pos.ne']
  · exact div_le_div_of_nonneg_right (rk_mono le_sup_left) (mul_pos a.pos b.pos).le

end WireSys.Sample

namespace ArithmeticIntersections.Arith.Place.Stamp

open Probability.Langlands

variable {R : Arith} {v : R.Place} {a b : ℝ} {X : R.B}

section

variable [R.NeutralTensor]

private def join (s t : v.Stamp a b X) : v.Stamp a b X :=
  ⟨s.Y ⊗ₒ t.Y, s.neutral.tensor t.neutral,
    (mul_pos s.pos t.pos).trans_eq (R.rank_tensor _ _).symm,
    (v.redTensor a b).cyl12 t.Y s.p ⊔ (v.redTensor a b).cyl13 s.Y t.p⟩

private def meet (s t : v.Stamp a b X) : v.Stamp a b X :=
  ⟨s.Y ⊗ₒ t.Y, s.neutral.tensor t.neutral,
    (mul_pos s.pos t.pos).trans_eq (R.rank_tensor _ _).symm,
    (v.redTensor a b).cyl12 t.Y s.p ⊓ (v.redTensor a b).cyl13 s.Y t.p⟩

/- bare sample: cyl unit x is pred (X ⊗ unit). -/
private def bare (x : (v.redPP a b).pred X) : v.Stamp a b X :=
  ⟨tUnit R.B, NeutralTensor.unit, zero_lt_one.trans_eq R.rank_unit.symm,
    (v.redTensor a b).cyl _ x⟩
end

section

variable [RankQuotients.{0}] (h : 0 < width a b) (e : v.Eval)

private def scaleLen : (e.chamber a b).toRawPP.Length where
  val p := (e.chamber a b).len p / width a b
  bot := by intro; rw [RawPP.Length.bot, zero_div]
  add f p := by rw [(e.chamber a b).len.add f p, add_div]

include h in
private lemma scale_top (X : R.B) :
    (scaleLen e) (⊤ : (e.chamber a b).pred X) = R.rank (R.gen X) := by
  change (e.chamber a b).len _ / _ = _
  rw [Eval.chamber_top, mul_div_cancel_left₀ _ h.ne']

/-- The evaluated window as a wire system (length divided by duration). -/
private def sys : WireSys R.B where
  toPP := (e.chamber a b).toPP
  len := scaleLen e
  strict := fun _ _ _ lt => div_lt_div_of_pos_right ((e.chamber a b).strict lt) h
  ten := e.chamberTensor a b
  len_unit := (scale_top h e _).trans R.rank_unit
  len_cyl Y _ p := by
    erw [scale_top h e Y]
    change (e.chamber a b).len ((e.chamberTensor a b).cyl _ _) / _ =
      (e.chamber a b).len _ / _ * _
    rw [Eval.chamber_len_cyl]; ring

private lemma mass (X : R.B) : (sys h e).mass X = R.rank (R.gen X) := scale_top h e X

private def sample (s : v.Stamp a b X) : (sys h e).Sample X :=
  ⟨s.Y, by rw [mass]; exact s.pos, e.Q a b s.p⟩

private lemma avg (s : v.Stamp a b X) :
    (sample h e s).avg = e.redLen a b s.p / width a b / R.rank (R.gen s.Y) := by
  rw [WireSys.Sample.avg, mass]
  change (e.chamber a b).len (e.Q a b _) / _ / _ = _
  erw [RankQuot.len_app]
  rfl

private lemma lenD (p q : (v.redPP a b).pred X) :
    (sys h e).len.dist (e.Q a b p) (e.Q a b q) =
      (e.redLen a b).dist p q / width a b := by
  rw [← (e.Q a b).dist_app p q]
  unfold RawPP.Length.dist
  exact (sub_div ..).symm

private lemma q12 {Y : R.B} (Z : R.B) (p : (v.redPP a b).pred (X ⊗ₒ Y)) :
    e.Q a b ((v.redTensor a b).cyl12 Z p) = (sys h e).ten.cyl12 Z (e.Q a b p) := by
  rw [TensorPP.cyl12, RawPP.Hom.app_map, Eval.Q_cyl]
  rfl

private lemma q13 {Z : R.B} (Y : R.B) (p : (v.redPP a b).pred (X ⊗ₒ Z)) :
    e.Q a b ((v.redTensor a b).cyl13 Y p) = (sys h e).ten.cyl13 Y (e.Q a b p) := by
  rw [TensorPP.cyl13, RawPP.Hom.app_map, q12 h]
  rfl

private lemma D (s t : v.Stamp a b X) :
    (sample h e s).D (sample h e t) = s.replica t (e.redLen a b) / width a b := by
  rw [WireSys.Sample.D, WireSys.replicaDist, RankPP.dist_eq, mass, mass]
  dsimp only [sample]
  rw [← q12, ← q13, lenD, div_right_comm]
  rfl

variable [R.NeutralTensor]

private lemma sample_join (s t : v.Stamp a b X) :
    sample h e (s.join t) = (sample h e s).join (sample h e t) := by
  dsimp only [sample, join, WireSys.Sample.join]
  rw [RawPP.Hom.app_sup, q12 h, q13 h]
  rfl

private lemma sample_meet (s t : v.Stamp a b X) :
    sample h e (s.meet t) = (sample h e s).meet (sample h e t) := by
  dsimp only [sample, meet, WireSys.Sample.meet]
  rw [RawPP.Hom.app_inf, q12 h, q13 h]
  rfl

private def rf : ReplicaField v.Eval (v.Stamp a b X) where
  join := join
  meet := meet
  rank s e := (sample h e s).avg
  d s t e := (sample h e s).D (sample h e t)
  continuous s := by
    simp_rw [avg, Eval.redLen_apply]
    exact ((Eval.continuous_len v _).div_const _).div_const _
  bdd := ⟨R.rank (R.gen X), fun s e => ⟨(sample h e s).avg_nonneg,
    (sample h e s).avg_le.trans_eq (mass h e X)⟩⟩
  symm _ _ _ := WireSys.Sample.D_comm ..
  tri _ _ _ _ := WireSys.Sample.D_triangle ..
  submod _ _ _ _ := by
    rw [sample_meet, sample_join, add_comm]
    exact WireSys.Sample.D_submod ..
  d_eq _ _ _ := by rw [sample_join, WireSys.Sample.D_eq_avg]
  rank_add _ _ _ := by rw [sample_meet, sample_join]; exact (WireSys.Sample.avg_pair _ _).1
  le_join _ _ _ := by rw [sample_join]; exact (WireSys.Sample.avg_pair _ _).2

private lemma d (s t : v.Stamp a b X) :
    (rf h).d s t e = s.replica t (e.redLen a b) / width a b :=
  D ..

private lemma d_bare (x : (v.redPP a b).pred X) (s : v.Stamp a b X) :
    (rf h).d (bare x) s e = s.err x (e.redLen a b) / width a b := by
  have eq : sample h e (bare x) = WireSys.Sample.bare (e.Q a b x) := by
    dsimp only [sample, bare]
    rw [Eval.Q_cyl]
    rfl
  have eq' : e.Q a b ((v.redTensor a b).cyl s.Y x) = (sys h e).ten.cyl _ (e.Q a b x) :=
    e.Q_cyl ..
  change (sample h e _).D _ = _
  erw [eq, WireSys.Sample.bare_D, WireSys.Sample.err, RankPP.dist_eq, mass]
  dsimp only [sample]
  rw [← eq', lenD, div_right_comm]
  rfl

end

open MeasureTheory

private lemma integral_redDist (p q : (v.redPP a b).pred X) :
    ∫ e, (e.redLen a b).dist p q ∂v.law = (v.redLen a b).dist p q := by
  simp only [RawPP.Length.dist, Eval.redLen_apply, redLen_apply]
  rw [integral_sub (v.integrable_len _) (v.integrable_len _),
    v.integral_len (v.isLocal_red_obj _), v.integral_len (v.isLocal_red_obj _)]

open Filter Topology

public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RealizesStamps.descendsWindows
    [RankQuotients.{0}] [R.NeutralTensor] (hr : RealizesStamps R) : DescendsWindows R := by
  intro v a b hab X Y hy hp p
  have h : 0 < width a b := by simp [width, hab]
  let s : v.Stamp a b X := ⟨Y, hy, hp, p⟩
  obtain ⟨w, hw, hw'⟩ := (rf h).exists_median v.law s
  simp_rw [d, replica, integral_div, integral_redDist] at hw
  have hl : Tendsto (fun n : ℕ × ℕ => (w n.1).replica (w n.2) (v.redLen a b)) atTop (𝓝 0) := by
    simpa only [replica, div_mul_cancel₀ _ h.ne', zero_mul] using hw.mul_const (width a b)
  obtain ⟨x, hx⟩ := hr v a b hab X w hl
  have ht : Tendsto (fun n => ∫ e, (rf h).d (bare x) (w n) e ∂v.law) atTop (𝓝 0) := by
    simp_rw [d_bare, err, integral_div, integral_redDist]
    simpa only [err, zero_div] using hx.div_const (width a b)
  refine ⟨x, fun e => ?_⟩
  have hz := hw' (bare x) ht e
  rw [d_bare, d, ← mul_div_assoc, div_le_div_iff_of_pos_right h, replica, err,
    ← mul_div_assoc, le_div_iff₀ (mul_pos s.pos s.pos), ← mul_assoc,
    div_mul_cancel₀ _ s.pos.ne'] at hz
  exact hz

end ArithmeticIntersections.Arith.Place.Stamp
end OAI.NumberTheory.Langlands
