module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClockTracks
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.GridTrial
import OAI.NumberTheory.Langlands.PPTerm.CostTopology

/-! # Trial forecast with moving inputs for a tracking clock -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

namespace Clock.Tracks
variable {c : T.Clock J} (h : c.Tracks y i)
include h

variable {S : WireSys B.R.N} {b : T.PortBeacon S} (e : S.Emb (T.prod J))
    (l : b.Levelled) (law : b.BeamLaw e i)
    (z : T.Z) (s : ℝ) {V : B.R.N → Type} {L : Type}
    (t : PPTrial V L X)

include l law

private theorem forecast (H : S.Sub) (mem : ∀ ⦃Y⦄ (x : H.sys.pred Y), (T.const y).mem (e (H.incl x)))
    (u : ∀ {Y}, V Y → H.sys.pred Y ⊕ T.unary.pred Y) (a : L → ℝ) :
    Tendsto (fun j => spin (b.read j) (b.heatAt j z) s t
      (fun k => Sum.elim H.incl.app (b.lift j z) (u k)) a)
      b.ultra (𝓝 ((c.read z s).val t
        (fun k => Sum.elim (e.comp H.incl).app (T.axis y).app (u k)) a)) := by
  obtain ⟨P,ζ,rfl⟩ := Port.exists_point T h.hi z
  obtain ⟨Y,r,hr⟩ := trial_of_grid t u a
  have a₁ := hr (e.comp H.incl) (T.axis y) (P.read ζ s) (s := s)
    (by rw [one_mul]; exact (P.line _).good _) one_pos
  simp only [one_mul,div_one] at a₁
  rw [h.same P ζ, a₁]
  have k : (P.read ζ s).voids 1 r (e.comp H.incl).app (T.axis y).app =
      b.forecast (P.addr ζ) s r H.incl.app id :=
    P.exact_grid l law H.incl.app (fun p => mem p) id ζ s r
  rw [k]
  apply (tendsto_const_nhds.sub ((l.regular ..).2 _)).congr
  intro j
  exact (hr H.incl (b.k.comp (T.D.action.act _)) _ ((l.sm _).good _)
    (b.heatAt_pos j (P.addr ζ))).symm

public theorem forecast_near
    (x : ∀ {Y}, V Y → (T.prod J).pred Y) (xs : b.ι → ∀ {Y}, V Y → S.pred Y)
    (a : L → ℝ) (w : b.ι → T.Z) (hw : Tendsto w b.ultra (𝓝 z))
    (gen : ∀ {Y} (k : V Y), (T.const y).mem (x k) ∨ (T.axis y).range.mem (x k))
    (hx : ∀ j {Y} (k : V Y), e (xs j k) = c.res (w j * b.tail j) (x k)) :
    Tendsto (fun j => spin (b.read j) (b.heatAt j z) s t (xs j) a)
      b.ultra (𝓝 ((c.read z s).val t x a)) := by
  let H := e.comap (T.const y)
  have ex (Y) (k : V Y) : ∃ u : H.sys.pred Y ⊕ T.unary.pred Y,
      Sum.elim (e.comp H.incl).app (T.axis y).app u = x k ∧
      Tendsto (fun j => dist (Sum.elim H.incl.app (b.lift j z) u) (xs j k)) b.ultra (𝓝 0) := by
    rcases gen k with g | ⟨v,hv⟩
    · have eq j : e (xs j k) = x k := (hx j k).trans ((h.tangent _).fixed g)
      obtain ⟨j⟩ := (b.ultra : Filter b.ι).nonempty_of_neBot
      have m : H.mem (xs j k) := Emb.mem_comap.mpr (by rw [eq]; exact g)
      refine ⟨.inl ⟨xs j k,m⟩, eq j, tendsto_const_nhds.congr fun j' => ?_⟩
      exact (dist_eq_zero.mpr (e.injective ((eq j).trans (eq j').symm))).symm
    · refine ⟨.inr v, hv, ?_⟩
      have ht : Tendsto (fun j => dist (T.D.action.act z v) (T.D.action.act (w j) v))
          b.ultra (𝓝 0) := by
        rw [← dist_self (T.D.action.act z v)]
        exact tendsto_const_nhds.dist (((l.ct _).tendsto _).comp hw)
      refine ht.congr fun j => ?_
      change _ = dist (b.lift j z v) (xs j k)
      rw [← e.dist_app, hx, ← hv, h.res_axis, PortBeacon.lift, law.fork,
        Emb.dist_app, T.D.action.act_mul_app, T.D.action.act_mul_app, Emb.dist_app]
  choose u val near using ex
  have k := h.forecast e l law z s t H (fun _ p => p.2) (u _) a
  simp only [val] at k
  refine k.congr_dist ?_
  simp only [Real.dist_eq]
  let y j {Y} (p : V Y) := Sum.elim H.incl.app (b.lift j z) (u Y p)
  have bd j := (l.sm j).spin_dist (b.heatAt_pos j z) s s t (y j) (xs j) a a
  simp only [sub_self, abs_zero, zero_mul, zero_add] at bd
  apply squeeze_zero (fun _ => abs_nonneg _) bd
  conv_rhs => rw [← t.cost_zero]
  apply t.tendsto_cost
  rintro Y (p|p)
  · simpa only [mul_zero,y,Sum.elim_inl] using (near Y p).const_mul (max s 0)
  · exact tendsto_const_nhds

end Clock.Tracks
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
