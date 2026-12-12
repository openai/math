module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers

/-!
# Transfers in archimedean calibration

*Arithmetic estimates* H norm, reducing the profile transfers to H6 and scalar test.

Sources, credits as elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena Filter SurfaceMetric Metric OAI.NumberTheory.Transcendence.Schanuel Circuit ShearCalibration
open scoped UpperHalfPlane Alphabet

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

section
variable [Plank]

lemma MarkedLines.Punctured.stands (h : P.Punctured) : Stands P := by
  intro z x hx
  obtain ⟨N,hN,m⟩ := ArchChart.ringCount h
  obtain ⟨p,hp⟩ := Plank.line (P.U z) (m z).1 (by
    have := (m z).1.to_subtype
    apply Set.one_lt_ncard_iff_nontrivial.mp
    rw [(m z).2]
    omega)
  obtain ⟨s,hs,_⟩ := HyperbolicMarking.exists_at hp x hx
  exact ⟨s,hs⟩

lemma MarkedLines.Punctured.smallArea [Keel] (h : P.Punctured) : P.SmallArea := by
  obtain ⟨N,_,m⟩ := ArchChart.ringCount h
  obtain ⟨C,hC,area⟩ := Plank.area N
  refine ⟨C,hC,fun u s => ?_⟩
  obtain ⟨g,hg⟩ := Keel.gown s.fleet.toModel
  exact ⟨g,hg,area (m u).1 (m u).2.le s.fleet.toModel hg⟩
end

theorem coverDepthLaw_holds [Keel] [Hull] : CoverDepthLaw := by
  constructor
  intro U p hp
  obtain ⟨g,hg⟩ := Keel.gown hp.toModel
  -- cf. Fleet to Coast in SurfaceEnergy.Planet.Heat.Anchored
  refine ⟨g, ⟨Hull.model_reg hp.toModel, hp.hol, Or.inr ⟨p,hp,hg⟩⟩, ?_⟩
  intro X _ f L h
  -- Lipschitz at local equality (cf. ConformalMetric.pitch_tension)
  refine ⟨⟨p default, L + 1, by positivity, 0, le_rfl⟩, fun x K hk => ?_⟩
  simp [Depth.bound] at hk
  filter_upwards [(Keel.mile hp.toModel hg).local_eq x] with z hz
  rw [hz]
  exact (h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

namespace ShearCalibration

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}

lemma blanket [Hoist] [Hull] (hp : Fleet .hyp p) {Q : Type} [Group Q] [Finite Q] (ρ : deck p →* Q) :
    ∃ (r : Roof p) (τ : deck r.b →* Q), ∀ γ, τ (r.ψ γ) = ρ γ := by
  obtain ⟨r,hr⟩ := Hoist.small_roof (Hull.model_reg hp.toModel) hp.hol hp.cap ρ.ker (Subgroup.finiteIndex_ker _)
  let e := r.ψ.liftOfSurjective (G₃ := Q) r.ψ_surj
  exact ⟨r, e ⟨ρ,hr⟩, fun γ => congrArg (fun z => z.val γ) (e.symm_apply_apply _)⟩

lemma cooling (δ : ℝ) (h : 0 < δ) :
    ∀ᶠ k in atTop, Real.exp (-k) ≤ δ * (Real.log k / k) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/δ))] with k hk he
  rw [Real.exp_neg, ← mul_div_assoc, le_div_iff₀ hk]
  exact (inv_mul_le_one_of_le₀ (Real.add_one_le_exp k |>.trans' (by simp)) (Real.exp_pos _).le).trans
    ((div_le_iff₀' h).mp he)

variable [Digit] {A : Arena} {X : Type} [Alphabet X]

lemma blown (π : Equiv.Perm X) (x : A X) (c : ℝ) :
    dist (run π x) (A.anchor X c) = dist x (A.anchor X c) := by
  simpa only [run_anchor] using dist_run π x (A.anchor X c)

theorem whistle [Hoist] [Hull] [ScalarTest.{1}] [H6Bound] (t : Therm) {D ε : ℝ}
    (hd : 0 < D) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
      {A : Arena} [A.Spry] {X : Type} [Alphabet X] [AddCommGroup X]
      {ρ} {f : ℍ → A X}, Oval t k D δ p ρ f →
      ∀ x y, Edges U (p x) (p y) D k → ∀ c : ℝ,
        dist (f y) (A.anchor X c) ≤ dist (f x) (A.anchor X c) + ε * √(Real.log k) := by
  obtain ⟨C,hC,test⟩ := ScalarTest.bound.{1}
  obtain ⟨d,depth,hd'⟩ := ((H6Bound.estimate D).and (eventually_gt_atTop 0)).exists
  let δ := ε^2 / (2 * C * (2 * D + d))
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨δ,pos,?_⟩
  filter_upwards [depth, cooling _ pos, eventually_gt_atTop 1] with k dep chill hk
  intro U p A _ X _ _ ρ f h x y edge c
  obtain ⟨r,τ,ht⟩ := blanket h.fleet ρ
  have str : Straits U (p x) (p y) D k := ⟨edge.ball_left, edge.ball_right, edge.sep⟩
  have tab := (dep.billed h.fleet h.eqv h.lip r τ ht str).base
  have tw : Twins U (r.b (r.q x)) (r.b (r.q y)) (-d*k) := by
    rw [r.comm,r.comm]; exact dep.twins str
  rw [← sub_le_iff_le_add']
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← neg_sq, neg_sub]
  refine (test h.finite r tw (fun γ => run (τ γ) (f x)) (fun γ => run (τ γ) (f y)) _
    _ _ (fun _ => blown _ _ c) (fun _ => blown _ _ c)).trans ?_
  have logpos : -d*k ≤ Real.log (dist (p x : ℂ) (p y : ℂ)) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le edge.sep)).mpr
      (le_trans (by linarith [Real.exp_pos (-d*k)] : Real.exp (-d*k) ≤ 2 * Real.exp (-d*k)) (dep.twins str).sep.le)
  rw [r.comm,r.comm]
  refine (mul_le_mul_of_nonneg_left (tab.trans (add_le_add h.price chill))
    (mul_nonneg hC.le (sub_nonneg.mpr logpos))).trans ?_
  have k0 := zero_lt_one.trans hk
  have lk := Real.log_pos hk
  calc
    _ ≤ C * ((2 * D + d) * k) * (δ * (Real.log k / k) + δ * (Real.log k / k)) := by
      gcongr
      have l := (Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le edge.sep))
      have b := (dist_le_norm_add_norm ..).trans (add_le_add edge.left edge.right)
      linarith [mul_le_mul_of_nonneg_left hk.le hd.le]
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt lk.le]
      unfold δ
      field_simp; ring

end ShearCalibration

namespace ArchChart

open LimitStates MovingFlags

lemma whistle_edge [Plank] (hp : P.Punctured) {x y : P.Y} (same : P.base x = P.base y)
    {C D k : ℝ} (hk : 0 ≤ k) (hc : 0 < C) (cd : D ≤ C)
    (a : P.Admits D k x) (b' : P.Admits D k y) (sep : 1 ≤ dist (P.z x) (P.z y)) :
    ∃ (s : HyperbolicMarking P (P.base y)) (w : ℍ), s.atMark = x ∧
      P.co (s.loft.mark w) = P.co y ∧ Edges (P.U (P.base y)) (s.p s.start) (s.p w) C k := by
  obtain ⟨s, hs⟩ := hp.stands _ _ same
  obtain ⟨w, hw⟩ := s.fleet.surj ⟨P.z y, P.mem y⟩
  have ov : P.co (s.loft.mark w) = P.co y := by erw [s.loft.over, hw]; rfl
  have edge : Edges (P.U (P.base y)) (s.p s.start) (s.p w) C k := by
    have ez : (s.p s.start : ℂ) = P.z x :=
      congrArg Prod.snd ((s.loft.over _).symm.trans (congrArg P.co hs))
    erw [ez, hw]
    have ball := (a.mono hk cd).ball
    rw [same] at ball
    exact ⟨a.small.trans cd, b'.small.trans cd, ball, (b'.mono hk cd).ball,
      (Real.exp_le_one_iff.mpr (by rw [neg_mul]; simp; positivity)).trans sep⟩
  exact ⟨s, w, hs, ov, edge⟩

theorem Solvent.transfers [Digit] [Plank] [Hoist] [Hull] [ScalarTest.{1}] [H6Bound]
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    {α : Type} {B : PeriodBounds.LimitStates.Batch α} [∀ j, (B.arena j).Spry] {k : LogScale B.U}
    {t : Therm} {f : Bank B P I} {m : Note B I}
    (h : E.Solvent k t f m) (hp : P.Punctured) :
    Transfers k f := by
  intro D ε he
  obtain ⟨C, cash, hc, cd⟩ := (h.often.and ((eventually_gt_atTop 0).and (eventually_ge_atTop D))).exists
  obtain ⟨δ, pos, cheap⟩ := whistle t hc he
  filter_upwards [cash δ pos, k.grows.eventually cheap,
    k.grows.eventually (eventually_ge_atTop 0)] with j paid ready hk
  intro K x y same a b' sep c
  obtain ⟨s,w,hs,ov,edge⟩ := whistle_edge hp same hk hc cd a b' sep
  have le := ready ((paid K).oval hp s) _ _ edge c
  rw [(paid K).change _ _ ov, blown, ← hs]
  exact le

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
