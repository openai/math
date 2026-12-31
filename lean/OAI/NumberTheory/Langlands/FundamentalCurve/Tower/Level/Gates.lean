module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.MillAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Vault
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.SplitGeometry
import OAI.NumberTheory.Langlands.FundamentalCurve.FarCrossing
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Graph gate construction

Given a mill with three splittings. Then applied using Vault.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

open Pattern
namespace Level

variable {L : T.Level} {q : LieQuotient T.K}
  {a b : Pattern L.Z}

section
open Filter

omit [B.R.NeutralTensor] [SecondCountableTopology T.K] in
/-- Common Lie descent via eventual descent of each smooth cylindrical profile. -/
private theorem descend (L : T.Level) :
    ∃ l : Filter {q : LieQuotient T.K // lie q ≤ L},
    l.NeBot ∧ ∀ (A : Pattern L.Z), A.IsProfile →
    ∀ᶠ j in l, ∃ A' : Pattern (TimeGroup j.1.G), A'.IsProfile ∧ A = A'.pull (projOfLE j.2) := by
  cases L with
  | lie q =>
    refine ⟨pure ⟨q, le_rfl⟩, by infer_instance, fun A h =>
      eventually_pure.mpr ⟨A, h, h.cutoff.ext (h.cutoff.pull _ (projOfLE_surjective _)) ?_⟩⟩
    intro z
    simp [TimeGroup.map]
    erw [projOfLE_refl (L := lie q)]
    rfl
  | full =>
    refine ⟨map (fun q => ⟨q, le_full _⟩) atTop, by infer_instance, ?_⟩
    intro (A : Pattern (TimeGroup T.K)) h
    rw [eventually_map]
    filter_upwards [h.cylTest.eventually] with q hq
    change ∃ A' : Pattern (TimeGroup q.G), A'.IsProfile ∧ A = A'.pull q.proj
    obtain ⟨f, hf, e⟩ := hq
    have n (z) : 0 ≤ f z := by
      obtain ⟨u, rfl⟩ := onto _ q.proj_surjective z
      exact (A.nonneg u).trans_eq (congrFun e u)
    have cyl : TimeGroup.CylTest f :=
      TimeGroup.cylTest_map hf (ContinuousMonoidHom.id _)
    have d := isCutoff_cutoff f cyl.continuous n cyl.hasCompactSupport
    exact ⟨_, ⟨d, cyl.cylSmooth⟩, h.cutoff.ext (d.pull _ q.proj_surjective) (congrFun e)⟩
end

variable [L.wires.Laws]

private theorem compare_pre {X Y Z P : B.R.NG}
    {i : Mor X P} {p : Mor P Y} {r : Mor Z X}
    (hi : L.wires.score.Strict i) (hp : L.wires.score.Strict p)
    (hr : L.wires.score.Strict r)
    (h : L.ground.Tests L.wires.score.nu a (L.compareOp i p)) :
    L.ground.Tests L.wires.score.nu a (L.compareOp (r ≫ₐ i) p) := by
  intro x y
  rw [compareOp, L.wires.seq.tr y hr.rat hi.rat, Mor.seq_assoc]
  exact L.wires.seq.swap.testsAt_left
    ((hi.tr y).seq (hp.tr x)).rat (hr.tr y) (h x y)

private theorem compare_post {X Y Z P : B.R.NG}
    {i : Mor X P} {p : Mor P Y} {s : Mor Y Z}
    (hi : L.wires.score.Strict i) (hp : L.wires.score.Strict p)
    (hs : L.wires.score.Strict s)
    (h : L.ground.Tests L.wires.score.nu b (L.compareOp i p)) :
    L.ground.Tests L.wires.score.nu b (L.compareOp i (p ≫ₐ s)) := by
  intro x y
  rw [compareOp, L.wires.seq.tr x hp.rat hs.rat, ← Mor.seq_assoc]
  exact L.wires.seq.testsAt_left
    ((hi.tr y).seq (hp.tr x)).rat (hs.tr x) (h x y)

variable [L.MillLaws]
private theorem split_aux (vault : L.Vault) (le : lie q ≤ L)
    {A C M u v F U : Pattern (TimeGroup q.G)}
    (hA : A.IsProfile) (hC : C.IsProfile) (hM : M.IsProfile)
    (pA : A ≠ 0) (pC : C ≠ 0) (pM : M ≠ 0) (pv : v ≠ 0)
    (hU : U.IsProfile)
    (g : Guard A F C) (c : Guard A.flip C U)
    (gu : Guard A u M) (gv : Guard M v C)
    (eu : a.Envelope (u.pull (projOfLE le))) (ev : b.Envelope (v.pull (projOfLE le))) :
    ∃ d : L.denoms.Split (F.pull (projOfLE le)) (U.pull (projOfLE le)) a b, L.Stamp d.op := by
  have ha := hA.cutoff.mass_pos pA
  have hc := hC.cutoff.mass_pos pC
  have hm : M.mass < C.mass := gv.mass_lt pM pv hC.cutoff
  obtain ⟨m, W, hw, pos, width, phase, splits⟩ := vault le (add_pos ha hc).le {A, C, M}
    (by simp) (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro _ (rfl | rfl | rfl)
      · exact ⟨hA, le_add_of_nonneg_right hc.le⟩
      · exact ⟨hC, le_add_of_nonneg_left ha.le⟩
      · exact ⟨hM, hm.le.trans (le_add_of_nonneg_left ha.le)⟩)
  have e : m.w - C.toProfile.mass = A.toProfile.mass := sub_eq_iff_eq_add.mpr hw
  have dC := splits _ ⟨C, by simp, rfl⟩
  rw [e] at dC
  obtain ⟨dC⟩ := dC
  obtain ⟨dA⟩ := splits _ ⟨A, by simp, rfl⟩
  obtain ⟨dM⟩ := splits _ ⟨M, by simp, rfl⟩
  have f : m.Provides L A.toProfile C.toProfile dC.i dA.p := ⟨le, dC.into, dA.onto⟩
  have fu : m.Provides L A.toProfile M.toProfile dM.i dA.p := ⟨le, dM.into, dA.onto⟩
  have fv : m.Provides L M.toProfile C.toProfile dC.i dM.p := ⟨le, dC.into, dM.onto⟩
  have hi := dC.into.firm.strict
  have hp := dA.onto.firm.strict
  have hm := dM.into.firm.strict
  have hn := dM.onto.firm.strict
  exact ⟨{
    X := _
    pos := f.outcome.target ▸ mul_pos pos ha
    Y := _
    i := dC.i
    p := dA.p
    i_strict := hi
    p_strict := hp
    has := f.outcome.denom hw c.caps hU
    tests := f.outcome.lower g.erodes
    left := dM.r ≫ₐ dM.i
    right := dM.p ≫ₐ dM.s
    add := dM.total
    left_strict := dM.strict_r.seq hm
    right_strict := hn.seq dM.strict_s
    left_soft := (compare_pre hm hp dM.strict_r (fu.outcome.lower gu.erodes)).soft eu
    right_soft := (compare_post hi hn dM.strict_s (fv.outcome.lower gv.erodes)).soft ev
  }, _, m, A, C, width, phase, hA, hC, ha, hc, hw, _, _, f, rfl,
    ⟨_, dC.strict_r, dC.ir⟩, ⟨_, dA.strict_s, dA.sp⟩⟩

variable [CylRules L.K]
private theorem split_of_triangle (vault : L.Vault) {F U : Pattern L.Z}
    (t : a.Triangle b F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hF : F.IsProfile) (margin : F.Margin U) (hU : U.IsProfile) :
    ∃ d : L.denoms.Split F U a b, L.Stamp d.op := by
  obtain ⟨A, C, M, u, v, hA, hC, hM, hu, hv, pA, pC, pM, eu, ev, g, c, gu, gv⟩ :=
    exists_profiles_split t ha hb ⟨hU.cutoff, margin⟩
  have pv := ev.ne_zero hb
  obtain ⟨_, _, d⟩ := descend L
  obtain ⟨⟨q, le⟩, ⟨F', -, rfl⟩, ⟨U', hU', rfl⟩, ⟨A', hA', rfl⟩, ⟨C', hC', rfl⟩,
    ⟨M', hM', rfl⟩, ⟨u', -, rfl⟩, ⟨v', -, rfl⟩⟩ :=
    ((d _ hF).and ((d _ hU).and ((d _ hA).and ((d _ hC).and ((d _ hM).and
      ((d _ hu).and (d _ hv))))))).exists
  rw [flip_pull] at c
  rw [guard_pull_iff (h := projOfLE_surjective le)] at g c gu gv
  apply split_aux vault le hA' hC' hM' _ _ _ _ hU' g c gu gv eu ev
  · rintro rfl; exact pA (pull_zero _)
  · rintro rfl; exact pC (pull_zero _)
  · rintro rfl; exact pM (pull_zero _)
  · rintro rfl; exact pv (pull_zero _)

public theorem gateResults_of_vault (vault : L.Vault) : L.GateResults where
  gate := by
    intro F U hF m hU hu
    obtain ⟨F', h', ne, e, k⟩ := (show F.Envelope U from ⟨hU.cutoff, m⟩).profile_between_nonzero hu
    obtain ⟨d, s⟩ := split_of_triangle vault (triangle_left F')
      (single_ne_zero _ _) ne h' k.margin hU
    exact ⟨{ d.toGate with tests := d.tests.mono e.le.2 }, s⟩
  split t ha hb m := split_of_triangle vault (t.guard m).triangle ha hb

end Level
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
