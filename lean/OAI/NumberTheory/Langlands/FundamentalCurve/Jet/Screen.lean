module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Balance.EdgeBalance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Tilt.TiltFrame
import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Degree bound by profile refinement

A screen is a rational cut filtered by rational grades with thin approximants.
This is the grade argument of `fc:M:filtration`, for profiles with translated
degrees. We use edge refinement, so that approximants of different quality at
different labels are fine. We obtain balance, a degree upper bound on each grade,
and exact saturation if sharp.

Also applies before qualification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter TimeGroup
open scoped Ac

variable {R : Arith}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (C S : R.Bundle) (F : Profile G → S.Cut) (X : (C.tensor S).Cut)
variable (dom : Profile G → Prop) (r h k : ℝ)

local notation "T" => C.tensor S
local notation "D" => AF.sub (tLeft C.gen)
local notation "Xgr" a:arg b:arg => grCut (D (F b)) (D (F a)) X

structure Screen : Prop where
  splits : Profile.Splits dom
  nonneg : 0 ≤ r
  anti : Antitone F
  rat {a} : dom a → S.Rational (F a)
  rank {a} : dom a → rk (F a) = S.rank - r * a.mass
  ratX : (T).Rational X
  thin (z : TimeGroup G) : ∃ y : C.Cut, C.Rational y ∧ rk y = h ∧ C.rd y = scale z * k ∧
    ∀ ε, 0 < ε → ∀ᶠ i in Profile.edge dom z,
      dist (Xgr i.1 i.2) (cylGrade C S (F i.2) (F i.1) y) ≤ r * (i.2 - i.1).mass * ε

namespace Screen

open CategoryTheory.Langlands

def slack (a b : Profile G) : ℝ :=
  h * (S.rd (F a) - S.rd (F b)) + r * (b-a).moment * k -
    ((T).rd (Xgr a b) - (T).rd (D (F b)))

local notation "Δ" => slack C S F X r h k

variable {C S F X dom r h k} (s : Screen C S F X dom r h k)
variable {a b c : Profile G}

include s

theorem rank_sub (ha : dom a) (hb : dom b) (le : a ≤ b) :
    rk (F a) - rk (F b) = r * (b-a).mass := by
  rw [s.rank ha, s.rank hb, Profile.mass_sub_of_le le]
  ring

theorem den (ha : dom a) : (T).Rational (D (F a)) := (s.rat ha).left_cyl C

theorem grade (ha : dom a) (hb : dom b) : (T).Rational (Xgr a b) :=
  (s.ratX.inf (s.den ha)).sup (s.den hb)

theorem split (ha : dom a) (hb : dom b) (hc : dom c) (ab : a ≤ b) (bc : b ≤ c) :
    Δ a b + Δ b c ≤ Δ a c ∧
    (Δ a c ≤ Δ a b + Δ b c →
     (T).sat (Xgr a c) ⊔ (T).sat (D (F b)) = (T).sat (Xgr a b)) := by
  have d := (tLeft C.gen).sub_mono (s.anti ab)
  have d' := (tLeft C.gen).sub_mono (s.anti bc)
  unfold slack
  rw [Profile.moment_sub_of_le ab, Profile.moment_sub_of_le bc,
    Profile.moment_sub_of_le (ab.trans bc)]
  constructor
  · have e := (s.grade ha hc).rd_super (s.den hb)
    rw [grCut_inf d' d, grCut_sup d'] at e
    linarith only [e]
  · intro e
    exact ((s.grade ha hc).sat_sup_of_rd_le (s.den hb)
      (by rw [grCut_inf d' d, grCut_sup d']; linarith only [e])).trans
      (congrArg _ (grCut_sup d' X))

variable [Ambient R]

theorem balance (ha : dom a) (hb : dom b) (ab : a ≤ b) :
    Cap C S (F b) (F a) (Xgr a b) h ∧
    rk (Xgr a b) - rk (D (F b)) = h * (rk (F a) - rk (F b)) := by
  obtain ⟨e,d⟩ := Balance.of_edge (Ranked.subrank _) (Ranked.subrank _) D h X
    (tLeft C.gen).sub_mono ((tLeft_exact _).sub_inf) F s.splits s.anti (fun z ε hε => by
      obtain ⟨y,_,ry,_,ht⟩ := s.thin z
      filter_upwards [ht ε hε, Profile.edge_valid dom z] with i he hi
      refine ⟨(tRight S.gen).sub y, fun v => ?_, ?_⟩
      · rw [Ranked.subrank_apply, Sb.rk_cyl_inf, ry]; rfl
      rw [Ranked.subrank_apply, Ranked.subrank_apply, s.rank_sub hi.1 hi.2.1 hi.2.2]
      exact he) ha hb ab
  simp only [Balance.deviation, Ranked.subrank_apply] at e d
  have hn : 0 ≤ h := by
    obtain ⟨_,_,rfl,_⟩ := s.thin 1
    exact rk_nonneg _
  have de := (tLeft C.gen).sub_mono (s.anti ab)
  refine ⟨⟨s.rat hb, s.rat ha, s.anti ab, le_grCut, grCut_le de, hn, fun v lo hi => ?_⟩, ?_⟩
  · rw [grCut_inf ((tLeft C.gen).sub_mono lo) ((tLeft C.gen).sub_mono hi),
      rk_grCut_sub ((tLeft C.gen).sub_mono lo)]
    linarith only [d v lo hi]
  · rw [rk_grCut_sub de]
    linarith only [e]

open _root_.MeasureTheory in
omit s in
private theorem moment (z : TimeGroup G) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in Profile.edge dom z,
      (i.2-i.1).mass * (scale z * k - ε) ≤ (i.2-i.1).moment * k := by
  have n := ((continuous_scale.mul continuous_const).tendsto z).eventually
    (le_mem_nhds (sub_lt_self (scale z * k) hε))
  refine (Profile.edge_support dom n).mono fun i hi => ?_
  rw [Profile.moment_eq_mass_weight, Profile.mass, Profile.mass, ← integral_mul_const,
    ← integral_mul_const]
  refine integral_mono ((i.2-i.1).integrable.mul_const _)
    ((Profile.integrable _).mul_const _) fun x => ?_
  dsimp only
  rw [Profile.weight_apply, one_mul, mul_comm (Real.exp _), mul_assoc]
  by_cases hx : (i.2-i.1) x = 0
  · simp only [hx, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hi hx) ((i.2-i.1).nonneg_apply x)

variable [TiltAPI]

theorem slack_penalty (ha : dom a) (hb : dom b) (ab : a ≤ b)
    (y : C.Cut) {n : ℝ} (hn : 0 ≤ n) :
    -Δ a b ≤ n * dist (Xgr a b) (cylGrade C S (F b) (F a) y) +
      r * ((b-a).mass * C.degree.reg n y - (b-a).moment * k) := by
  obtain ⟨cap, eq⟩ := s.balance ha hb ab
  have t := ((TiltAPI.tiltLaws C S _ _).bound cap (Tilt.penalty_reg C hn y)).2 eq
  rw [s.rank_sub ha hb ab, ← (s.grade ha hb).coe_rd, ← (s.den hb).coe_rd,
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at t
  unfold slack
  unfold Bundle.rd at *
  linarith only [t]

private theorem approx_slack (z : TimeGroup G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in Profile.edge dom z, -Δ i.1 i.2 ≤ r * (i.2 - i.1).mass * (3 * ε) := by
  obtain ⟨y,ry,_,dy,ht⟩ := s.thin z
  obtain ⟨n,hn,hny⟩ : ∃ n : ℝ, 0 < n ∧ C.degree.reg n y ≤ scale z * k + ε := by
    apply Eventually.exists (f := atTop)
    refine (eventually_gt_atTop 0).and ?_
    simp_rw [← EReal.coe_le_coe_iff]
    apply (C.degree.tendsto_reg y).eventually (p := fun d => d ≤ ↑(scale z * k + ε))
    refine ge_mem_nhds ?_
    change C.d y < _
    rw [← ry.coe_rd, dy, EReal.coe_lt_coe_iff]
    exact lt_add_of_pos_right _ hε
  filter_upwards [Profile.edge_valid dom z, ht _ (div_pos hε hn), moment z k hε] with i hi he hm
  apply (s.slack_penalty hi.1 hi.2.1 hi.2.2 y hn.le).trans
  rw [← mul_div_assoc, le_div_iff₀' hn] at he
  apply (add_le_add he (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hny
    (i.2-i.1).mass_nonneg) hm) s.nonneg)).trans
  exact le_of_eq (by ring)

theorem bound (ha : dom a) (hb : dom b) (ab : a ≤ b) : 0 ≤ Δ a b := by
  have h (ε) (hε : 0 < ε) : -Δ a b ≤ r * (b-a).mass * (3 * ε) := by
    refine s.splits.induction_edge (fun a b => -Δ a b ≤ r * (b-a).mass * (3 * ε))
      ?_ (fun z => s.approx_slack z hε) ha hb ab
    intro a b c ha hb hc ab bc k l
    rw [Profile.mass_sub_of_le ab] at k
    rw [Profile.mass_sub_of_le bc] at l
    rw [Profile.mass_sub_of_le (ab.trans bc)]
    linarith only [k,l,(s.split ha hb hc ab bc).1]
  have he := ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Set.Ioi 0)) (tendsto_nhdsWithin_of_tendsto_nhds
    ((tendsto_id.const_mul 3).const_mul (r * (b-a).mass)))
    (eventually_mem_nhdsWithin.mono h)
  simpa using he

theorem tight (ha : dom a) (hb : dom b) (hc : dom c) (ab : a ≤ b) (bc : b ≤ c)
    (e : Δ a c ≤ 0) :
    Δ a b = 0 ∧ Δ b c = 0 ∧
      (T).sat (Xgr a c) ⊔ (T).sat (D (F b)) = (T).sat (Xgr a b) := by
  obtain ⟨d,p⟩ := s.split ha hb hc ab bc
  have x := s.bound ha hb ab
  have y := s.bound hb hc bc
  exact ⟨by linarith, by linarith, p (by linarith)⟩

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
