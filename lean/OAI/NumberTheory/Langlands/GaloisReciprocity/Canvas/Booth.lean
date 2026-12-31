module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Assemble
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.AirwavesService
public import OAI.ArithmeticGeometry.Langlands.RedBounds

/-!
# Workshop on a Bakery stem

Digit levels survive a single good-prime set. Thus stem supplies all
the facilities in the geometry powering the Angular extraction.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open ArithmeticGeometry.Langlands
open Angular Tiles FundamentalCurve LieQuotient Real _root_.Filter

private lemma cost (a : ℝ) :
    ∀ᶠ T in atTop, a * digits T ≤ precision T ^ 2 := by
  filter_upwards [tendsto_precision.eventually (eventually_ge_atTop a),
    tendsto_exp_atTop.eventually (eventually_ge_atTop 2)] with T h ht
  change a ≤ precision T at h
  have he : (digits T : ℝ) ≤ precision T := by
    unfold precision digits
    rw [show 3*T = 2*T + T by ring, exp_add, two_mul T, exp_add]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    nlinarith [sq_nonneg (exp T - 2),
      mul_nonneg (sq_nonneg (exp T)) (sub_nonneg.mpr ht)]
  rw [sq]
  exact mul_le_mul h he (by positivity) (exp_pos _).le

open scoped Meridian

variable [PeriodRings] [RedBounds] [HaveLeaf]

lemma hasLevels {B : Base} {Ω : Tower B} [B.Valid] [Ω.Valid]
    {S : Song Ω.K} {q : LieQuotient Ω.K} {h : Nat.Primes → Ω.K}
    (hv : S.Valid) (hq : Heard S q) (hd : Drums h) :
    HasLevels S q h := by
  intro C U
  have hc := U.geometric.isContinuous
  obtain ⟨a, ha⟩ := U.rep.logRD_sup_level hc U.geometric.finitelyRamified S.border
  filter_upwards [cost a] with T hT
  let E : GField := S.border ⊔ U.rep.level (digits T)
  have hs (σ) (hm : σ ∈ S.M.S) (he : U.rep σ = 1) : E.proj σ = 1 := by
    rw [E.proj_eq_one]
    rw [show E.toLField = _ from GField.toLField_sup _ _, LField.U_sup]
    refine ⟨S.u_border.symm ▸ hm, ?_⟩
    change σ ∈ (U.rep.level (digits T)).U.toSubgroup
    rw [U.rep.U_level hc, MonoidHom.mem_ker]
    rw [← map_one (U.rep.red _)]
    unfold ZpMatRep.red
    simp [he]
  obtain ⟨c, hc', he⟩ := center hq hd (q ⊔ artin Ω.K E) le_sup_left
    (fun p => hq.survives hv U E hs)
  exact ⟨c, E, hc', le_sup_left, he.symm ▸ le_sup_right,
    (ha (digits T) (by unfold digits; exact Nat.ceil_pos.mpr (exp_pos _))).trans hT,
    fun {_ _} => (U.rep.level_le_iff hc _ E).mp le_sup_right _ _⟩

open Chamber

variable {u : Stem} [u.B.Valid] [u.T.Valid]

omit [RedBounds] in
private lemma facilities (hu : u.Grows) {Q : Pitch.Geo → Prop}
    (hall : ∀ (c : Backdrop u.T) [c.Valid] (s : u.Shoot c)
      (p : Pitch.Pixel c.sky), p.FiniteSpan → Q (s.geo p))
    (S : Song u.T.K) (q : LieQuotient u.T.K) (h : Nat.Primes → u.T.K) :
    Facilities Q S q h := by
  intro C U
  obtain ⟨v, -, hv⟩ := hu.rim U.rep U.geometric U.effective S.border
  refine ⟨v, fun {T c E} L => ?_⟩
  have := L.genuine
  obtain ⟨s⟩ := hu.shoot c
  exact ⟨_, s.F, u.C,
    s.sound, s.excess, s.sampling, s.pad, hu.climate,
    ⟨_, _, s.D .low, hu.mount, hu.atlas, hu.unit, s.deck _⟩,
    hall c s,
    (show mic u.C = u.C.mic by simp only [mic, Climate.mic, one_div]).symm ▸
      hv c s L.tag (fun x => toArtin_proj L.label x)⟩

theorem booth [AirwavesService] [u.B.R.NeutralTensor]
    (hch : PNT.ChebotarevLaw .sharp) (hr : Ribbon.Theorem)
    (hu : u.Grows)
    {S : Song u.T.K} {q : LieQuotient u.T.K} {h : Nat.Primes → u.T.K}
    (hS : S.Valid) (hq : Heard S q) (hd : Drums h) :
    ∃ Q, Airwaves Q ∧ Workshop Q S q (good q) h := by
  obtain ⟨Q, hQ, hall⟩ := AirwavesService.serve u hu.toValid
  exact ⟨Q, hQ, workshop hch hr hS hq hd
    (hasLevels hS hq hd) (facilities hu hall _ _ _)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
