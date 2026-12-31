module

public import OAI.NumberTheory.Langlands.AssayIdentity
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Separation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.WireSys.Action
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.EarlyClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Assays for simultaneous escape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open Arith WireSys Filter Topology

private theorem clear_inf {R : Arith} {X : R.Bundle} (hn : X.Neutral) {y z : X.Cut}
    (hy : X.Clear y) (hz : X.Clear z) : X.Clear (y ⊓ z) := by
  have h := X.d_add_d_le y z
  unfold Bundle.Clear at *
  rw [hy,hz,zero_add] at h
  exact (hn.nonpos _).antisymm (h.trans (add_le_of_nonpos_left (hn.nonpos _)))

variable {B : Base} [B.R.Ambient] {T : Tower B} {X : B.R.N} {J : Type}

private theorem meet_cyl (s : Finset J) (p : J → T.unary.pred X) (z : J → T.Z) (Y : B.R.N) :
    T.D.action.meet s (fun j => T.unary.ten.cyl Y (p j)) z =
      T.unary.ten.cyl Y (T.D.action.meet s p z) := by
  classical
  induction s using Finset.induction with
  | empty => simp [RightAct.meet]
  | @insert _ _ _ ih =>
    simp only [RightAct.meet, Finset.inf_insert] at *
    rw [ih, Emb.app_cyl, TensorPP.cyl_inf]

variable (hd : T.D.sub.CodesDense) (hs : T.D.ScalesDegree)
    {pω : Passage UFrame.omega (fun _ => B.R) B.R}
    {m : Map B.R B.R} (D : Diagonal pω m)

include hd hs

private theorem meet_clear (s : Finset J) (p : J → T.unary.pred X)
    (z : ℕ → J → T.Z)
    (hz : ∀ j ∈ s, Tendsto (fun i => (z i j).1.toAdd) UFrame.omega.f atBot) :
    ∃ y, (D.bridge (B.R.ofN X)).Cut (fun i => (T.D.action.meet s p (z i)).val) y ∧
      (m.bundle (B.R.ofN X)).Clear y := by
  classical
  have hn := (D.bridge (B.R.ofN X)).neutral (.of_forall fun _ => B.R.neutral_ofN X)
  induction s using Finset.induction with
  | empty =>
    simp only [RightAct.meet, Finset.inf_empty]
    refine ⟨_, Bridge.Cut_top _, (hn.nonpos _).antisymm ?_⟩
    simpa only [hn.deg, EReal.coe_zero] using (m.bundle (B.R.ofN X)).deg_le_d_top
  | @insert j s _ ih =>
    obtain ⟨y, hy, hyc⟩ := ih (fun k hk => hz k (Finset.mem_insert_of_mem hk))
    obtain ⟨w, hw, hwc⟩ := (D.bridge (B.R.ofN X)).early_clear hd hs (p j)
      (hz _ (Finset.mem_insert_self j s))
    simp only [RightAct.meet, Finset.inf_insert]
    exact ⟨_, hw.inf hy, clear_inf hn hwc hyc⟩

variable [LevelSourceAPI] [PersistenceAPI] [AtlasMapAPI] [KernelAPI]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]

include D

private theorem eventually_assay (hp : B.Preserves B m)
    (A : T.Atlas) [A.Valid] (s : Finset J) (p : J → T.unary.pred X)
    {q : (B.R.ofN X).Cut} (hq : T.sample.Core (B.R.ofN X) q)
    {d ε w : ℝ} (h : ↑d ≤ (B.R.ofN X).d q) (hw : 0 < w) (he : -d < ε * w) :
    ∃ b, ∀ z, (∀ j ∈ s, (z j : T.Z).1.toAdd ≤ b) →
      |rk (q ⊓ (T.D.action.meet s p z).val) -
        rk (A.label.source.sections T.sample w (B.R.ofN X) q ⊓
          Sb.tensor (T.D.action.meet s p z).val ⊤) / (A.tape.mult * w)| < ε := by
  by_contra! hab
  choose z hz hbad using fun i : ℕ => hab (-i)
  have ht j (hj : j ∈ s) : Tendsto (fun i => (z i j).1.toAdd) UFrame.omega.f atBot :=
    tendsto_atBot_mono (fun i => hz i j hj)
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop)
  obtain ⟨y, hr, hy⟩ := meet_clear hd hs D s p z ht
  obtain ⟨i, hi⟩ := (A.assay_error D hp hq hr hy h hw he).exists
  exact (hbad i).not_gt hi

omit D hd hs [LevelSourceAPI] [PersistenceAPI] [AtlasMapAPI] [KernelAPI] [B.Valid] [T.Valid]
  [SecondCountableTopology T.K] in
private theorem inf_error (q q' r : T.unary.pred X) :
    |rk (q ⊓ r) - rk (q' ⊓ r)| ≤ dist q q' := by
  calc
    _ ≤ dist (q ⊓ r) (q' ⊓ r) := abs_rk_sub_le_rdist ..
    _ ≤ dist (q ⊔ r) (q' ⊔ r) + dist (q ⊓ r) (q' ⊓ r) := le_add_of_nonneg_left dist_nonneg
    _ ≤ dist q q' + dist r r := rdist_sup_add_rdist_inf ..
    _ = _ := by simp

theorem separationTest (hp : B.Preserves B m) (A : T.Atlas) [A.Valid] :
    T.D.action.SeparationTest (fun z => z.1.toAdd) where
  time _ _ := rfl
  shift := by
    intro X q x b ε hε
    let L : T.Level := .full
    have hx := (L.mem_iff_core (Y := X) _).mp x.property
    have hq := (L.mem_iff_core (Y := X) _).mp q.property
    let f (z : L.Z) := rk (L.sample.act (B.R.ofN X) z x.val ⊓ q.val)
    have h1 : (⨅ z, f z) < rk (q ⊓ x) + ε := by
      have hl : (⨅ z, f z) ≤ f 1 := ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact rk_nonneg _⟩ _
      apply hl.trans_lt
      rw [inf_comm q]
      unfold f
      rw [hx.act_one]
      exact lt_add_of_pos_right (rk (x ⊓ q)) hε
    let z : ℝ → L.Z := fun t => (.ofAdd t, 1)
    have ht : Tendsto z atBot (comap TimeGroup.scale (𝓝 0)) :=
      tendsto_comap_iff.mpr Real.tendsto_exp_atBot
    obtain ⟨t,ht,h⟩ := ((eventually_le_atBot b).and
      (((L.sample_action.tendsto_rk_inf hx hq.visible).comp ht).eventually (gt_mem_nhds h1))).exists
    refine ⟨z t, ht, ?_⟩
    rw [inf_comm q]
    change rk (L.D.sub.incl (L.D.action.act (z t) x) ⊓ q.val) ≤ _
    rw [← L.D.eval_incl, L.eval_eq_act]
    exact le_of_lt h
  assay := by
    intro J s X p q ε hε
    have hε' := half_pos hε
    obtain ⟨q', hfin, hdist⟩ := Metric.mem_closure_iff.mp (hd X q) _ hε'
    obtain ⟨d, -, hd'⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr hfin)
    obtain ⟨w, hw⟩ := exists_gt (max 0 (-d / (ε / 2)))
    obtain ⟨hw,he⟩ := max_lt_iff.mp hw
    let L : T.Level := .full
    have hq : T.sample.Core (B.R.ofN X) q'.val :=
      (L.mem_iff_core (Y := X) _).mp q'.property
    obtain ⟨b, hb⟩ := eventually_assay hd hs D hp A s p hq hd'.le hw
      ((div_lt_iff₀' hε').mp he)
    have ha : A.label.source.Good T.sample 1 := A.isTape.source_good
    let Y := (ha.source.neutral hw.le).inN
    let c : B.R.wires.pred (X ⊗ₒ Y) := A.label.source.sections T.sample w (B.R.ofN X) q'.val
    have hn := B.R.neutral_ofN (X ⊗ₒ Y)
    have hc : (B.R.ofN (X ⊗ₒ Y)).Clear c :=
      ha.sectionLaws.clear_sections hw.le hq
    have hc' : L.D.sub.mem c := (L.mem_iff_core c).mpr (L.sample_action.core_clear hn hc)
    refine ⟨X ⊗ₒ Y, fun j => T.unary.ten.cyl Y (p j), ⟨c,hc'⟩, A.tape.mult * w, b,
      ?_, mul_pos ha.source.mult_pos hw, fun z hz => ?_⟩
    · intro g
      apply L.D.sub.incl.injective
      exact (L.D.eval_incl g ⟨c,hc'⟩).symm.trans
        ((L.eval_eq_act g c).trans (L.sample_action.act_clear hn hc g))
    · rw [meet_cyl]
      let r := T.D.action.meet s p z
      change |rk (q ⊓ r) - rk (c ⊓ B.R.wires.ten.cyl Y r.val) / _| ≤ ε
      rw [wires_cyl, ← Sb.tensor_top]
      apply (abs_sub_le _ (rk (q' ⊓ r)) _).trans
      exact (add_le_add ((inf_error q q' r).trans hdist.le) (hb z hz).le).trans (by linarith)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
